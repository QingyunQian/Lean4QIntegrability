module

public import Lean4QIntegrability.Core.Blockade.BridgeTrace

/-! # Trace of two disjoint endpoint-preserving operators

Four distinguished sites cut a periodic configuration into two windows and
two gaps. Each gap is itself a bridge, including when its endpoints are
adjacent. No separation beyond disjointness of the windows is required. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Chain

variable {L m a b : ℕ}

private theorem bridge_card (n : ℕ) (x y : Fin 2) :
    Fintype.card (BridgeBasis n x y) = bridgeCount n x y := by
  unfold BridgeBasis
  rw [Fintype.card_subtype, Finset.card_filter, bridgeCount]

private theorem join_bridges (m n : ℕ) (x z : Fin 2) :
    ∑ y, bridgeCount m x y * bridgeCount n y z = bridgeCount (m + 1 + n) x z := by
  rw [Fin.sum_univ_two, add_comm]
  simp only [bridgeCount_eq_fib, Fin.val_zero, Fin.val_one, Nat.sub_zero]
  convert (Nat.fib_add (m + 1 - x.val) (n + 1 - z.val)).symm using 2
  all_goals congr 2 <;> omega

private abbrev FourBridges (m a b : ℕ) :=
  Σ x : Fin 2, Σ y : Fin 2, Σ z : Fin 2, Σ t : Fin 2,
    BridgeBasis m x y × BridgeBasis m z t × BridgeBasis a y z × BridgeBasis b t x

private theorem four_card (len : 2 * (m + 2) + a + b = L) :
    Fintype.card (Basis .periodic L) = Fintype.card (FourBridges m a b) := by
  have reorder (w x y z : ℕ) : w * (x * (y * z)) = w * (y * (x * z)) := by ac_rfl
  simp only [FourBridges, Fintype.card_sigma, Fintype.card_prod, bridge_card]
  simp_rw [show ∀ x y z t : Fin 2,
      bridgeCount m x y * (bridgeCount m z t * (bridgeCount a y z * bridgeCount b t x)) =
      bridgeCount m x y * (bridgeCount a y z * (bridgeCount m z t * bridgeCount b t x))
    from fun _ _ _ _ => reorder _ _ _ _, ← Finset.mul_sum, join_bridges]
  rw [← periodicCount, periodicCount_eq_fib, Fin.sum_univ_two, (bridgeCounts _).1,
    (bridgeCounts _).2.2.2, add_comm]
  congr 2 <;> omega

private theorem compose (i : Fin L) (p q : ℕ) :
    offset (offset i p) q = offset i (p + q) := by
  apply Fin.ext
  simp only [offset_val, Nat.mod_add_mod, Nat.add_assoc]

private def portion (v : Basis .periodic L) (j k : Fin L) (n : ℕ)
    (stop : offset j (n + 1) = k) : BridgeBasis n (v.val j) (v.val k) :=
  ⟨blockInterior j n v.val, by rw [← stop]; exact blockLabel_legal j n v⟩

private def cutFour (len : 2 * (m + 2) + a + b = L) (i : Fin L)
    (v : Basis .periodic L) : FourBridges m a b :=
  let j := offset i (m + 1)
  let k := offset i (m + 2 + a)
  let l := offset k (m + 1)
  ⟨v.val i, v.val j, v.val k, v.val l, portion v i j m rfl, portion v k l m rfl,
    portion v j k a (by dsimp [j, k]; rw [compose]; congr 1; omega),
    portion v l i b (by
      dsimp [l, k]
      rw [compose, compose, show m + 2 + a + (m + 1 + (b + 1)) = L by omega]
      exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))⟩

private def readFour : FourBridges m a b → Fin 2 × Fin 2 × Fin 2 × Fin 2 ×
    Bits m × Bits m × Bits a × Bits b
  | ⟨x, y, z, t, u, v, s, r⟩ => (x, y, z, t, u.val, v.val, s.val, r.val)

private theorem same_arc {j : Fin L} {n : ℕ} {x y : Bits L} (first : x j = y j)
    (inner : blockInterior j n x = blockInterior j n y) (d : ℕ) (hd : d ≤ n) :
    x (offset j d) = y (offset j d) := by
  cases d with
  | zero =>
    rw [show offset j 0 = j from Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])]
    exact first
  | succ d => exact congrFun inner ⟨d, by omega⟩

private theorem cutFour_bijective (len : 2 * (m + 2) + a + b = L) (i : Fin L) :
    Function.Bijective (cutFour len i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, four_card len⟩
  intro u v eq
  have raw := congrArg readFour eq
  simp only [cutFour, readFour, portion, Prod.mk.injEq] at raw
  obtain ⟨x, y, z, t, left, right, gap, back⟩ := raw
  apply Subtype.ext
  funext j
  obtain ⟨d, rfl⟩ := Finite.surjective_of_injective (shift i le_rfl).injective j
  rw [shift_apply]
  by_cases h₁ : d.val ≤ m
  · exact same_arc x left _ h₁
  by_cases h₂ : d.val ≤ m + 1 + a
  · have h := same_arc y gap (d.val - (m + 1)) (by omega)
    rw [compose, Nat.add_sub_of_le (by omega : m + 1 ≤ d.val)] at h
    exact h
  by_cases h₃ : d.val ≤ m + 2 + a + m
  · have h := same_arc z right (d.val - (m + 2 + a)) (by omega)
    rw [compose, Nat.add_sub_of_le (by omega : m + 2 + a ≤ d.val)] at h
    exact h
  have h := same_arc t back (d.val - (m + 2 + a + (m + 1))) (by omega)
  rw [compose i, compose, Nat.add_sub_of_le (by omega : m + 2 + a + (m + 1) ≤ d.val)] at h
  exact h

private theorem pair_diagonal (len : 2 * (m + 2) + a + b = L) (i : Fin L)
    (D E : BridgeOperator m) (x : Basis .periodic L) :
    let A := bridgeRegion (by omega : m + 2 ≤ L) i D
    let B := bridgeRegion (by omega : m + 2 ≤ L) (offset i (m + 2 + a)) E
    (A * B) x x = A x x * B x x := by
  dsimp only
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
  intro y _ hy
  rw [bridgeRegion_apply, bridgeRegion_apply]
  split_ifs with left right
  · exfalso
    apply hy
    apply Subtype.ext
    funext k
    by_cases off : ∀ j : Fin m, offset i (j.val + 1) ≠ k
    · exact (left k off).symm
    push Not at off
    obtain ⟨j, rfl⟩ := off
    apply right
    intro q eq
    rw [compose] at eq
    have bad : (⟨m + 2 + a + (q.val + 1), by omega⟩ : Fin L) = ⟨j.val + 1, by omega⟩ :=
      (shift i le_rfl).injective eq
    have : m + 2 + a + (q.val + 1) = j.val + 1 := congrArg Fin.val bad
    omega
  all_goals simp

/-- The trace of a product on two disjoint windows factors into sector
traces and the counts of legal fillings of the two intervening gaps.
A gap may be empty, in which case its endpoints must be compatible. -/
theorem trace_bridgeRegion_mul_bridgeRegion (len : 2 * (m + 2) + a + b = L) (i : Fin L)
    (D E : BridgeOperator m) :
    Matrix.trace (bridgeRegion (by omega : m + 2 ≤ L) i D *
      bridgeRegion (by omega : m + 2 ≤ L) (offset i (m + 2 + a)) E) =
      ∑ x, ∑ y, ∑ z, ∑ t, (D x y).trace * (E z t).trace *
        (bridgeCount a y z : ℂ) * (bridgeCount b t x : ℂ) := by
  let f : FourBridges m a b → ℂ :=
    fun ⟨x, y, z, t, u, v, _, _⟩ => D x y u u * E z t v v
  have eq (q : Basis .periodic L) :
      (bridgeRegion (by omega : m + 2 ≤ L) i D *
        bridgeRegion (by omega : m + 2 ≤ L) (offset i (m + 2 + a)) E) q q =
        f (cutFour len i q) := by
    rw [pair_diagonal len, bridgeRegion_apply, bridgeRegion_apply,
      ite_eq_left (fun _ _ => rfl), ite_eq_left (fun _ _ => rfl)]
    exact congrArg₂ (· * ·)
      (bridgeEntry_apply D _ _ (portion q i _ m rfl) (portion q i _ m rfl))
      (bridgeEntry_apply E _ _ (portion q (offset i (m + 2 + a)) _ m rfl)
        (portion q (offset i (m + 2 + a)) _ m rfl))
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, eq]
  refine Eq.trans ((Equiv.ofBijective _ (cutFour_bijective len i)).sum_comp f) ?_
  simp only [FourBridges, Fintype.sum_sigma, Fintype.sum_prod_type, f, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, bridge_card, nsmul_eq_mul, Nat.cast_mul,
    Matrix.trace, Matrix.diag_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ac_rfl

end
end Lean4QIntegrability.Blockade
