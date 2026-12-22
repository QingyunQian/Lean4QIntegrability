module

public import Lean4QIntegrability.Core.Blockade.Counting

/-! # Exact frequency of a prescribed substring on a blockade ring

A marked site, the next `m` bits and the following site form a block.
Cutting the ring at the two endpoints leaves two complementary paths
between them. The complementary path counts all extensions of the block. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

variable {L m n : ℕ}

/-- Read the `m` sites strictly between `i` and `i + m + 1` in the positive
cyclic direction. The initial site is excluded. -/
def blockInterior (i : Fin L) (m : ℕ) (x : Bits L) : Bits m :=
  fun j => x (Chain.offset i (j.val + 1))

/-- The marked bit, the `m` interior bits and the final bit of a legal ring.
The resulting word has `m + 2` sites and may cross site zero. -/
def blockLabel (i : Fin L) (m : ℕ) (x : Basis .periodic L) : Fin 2 × Bits m × Fin 2 :=
  (x.val i, blockInterior i m x.val, x.val (Chain.offset i (m + 1)))

/-- Number of legal configurations whose block beginning at `i` has
left bit `a`, interior word `w` and right bit `z`. -/
def blockCount (i : Fin L) (a : Fin 2) (w : Bits m) (z : Fin 2) : ℕ :=
  Fintype.card {x : Basis .periodic L // blockLabel i m x = (a, w, z)}

private theorem compose (i : Fin L) (a b : ℕ) :
    Chain.offset (Chain.offset i a) b = Chain.offset i (a + b) := by
  apply Fin.ext
  simp only [Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc]

private theorem arc_legal_iff (i : Fin L) (m : ℕ) (x : Bits L) :
    LegalBridge (x i) (x (Chain.offset i (m + 1))) (blockInterior i m x) ↔
      ∀ j : Fin (m + 1), x (Chain.offset i j.val) = 0 ∨
        x (Chain.offset (Chain.offset i j.val) 1) = 0 := by
  have start (j : Fin (m + 1)) :
      (Fin.cons (x i) (blockInterior i m x) : Bits (m + 1)) j = x (Chain.offset i j.val) := by
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.val_zero, show Chain.offset i 0 = i from
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])]
    | succ j => rw [Fin.cons_succ]; rfl
  have next (j : Fin (m + 1)) :
      (Fin.snoc (blockInterior i m x) (x (Chain.offset i (m + 1))) : Bits (m + 1)) j =
        x (Chain.offset i (j.val + 1)) := by
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast j => rw [Fin.snoc_castSucc]; rfl
  simp only [LegalBridge, start, next, compose]

theorem blockLabel_legal (i : Fin L) (m : ℕ) (x : Basis .periodic L) :
    LegalBridge (blockLabel i m x).1 (blockLabel i m x).2.2 (blockLabel i m x).2.1 :=
  (arc_legal_iff i m x.val).mpr fun _ => x.property _ (Finset.mem_univ _)

private theorem split_ring (i : Fin L) (len : m + 1 + (n + 1) = L) (P : Fin L → Prop) :
    (∀ j, P j) ↔ (∀ j : Fin (m + 1), P (Chain.offset i j.val)) ∧
      (∀ j : Fin (n + 1), P (Chain.offset (Chain.offset i (m + 1)) j.val)) := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, ?_⟩
  rintro ⟨left, right⟩ j
  obtain ⟨d, rfl⟩ := Finite.surjective_of_injective (Chain.shift i le_rfl).injective j
  by_cases e : d.val < m + 1
  · exact left ⟨d.val, e⟩
  have h := right ⟨d.val - (m + 1), by omega⟩
  rw [compose, Nat.add_sub_of_le (by omega : m + 1 ≤ d.val)] at h
  exact h

private def cut (i : Fin L) (m n : ℕ) (x : Bits L) : (Fin 2 × Bits m × Fin 2) × Bits n :=
  ((x i, blockInterior i m x, x (Chain.offset i (m + 1))),
    blockInterior (Chain.offset i (m + 1)) n x)

private theorem cut_bijective (i : Fin L) (len : m + 1 + (n + 1) = L) :
    Function.Bijective (cut i m n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    simp only [cut, Prod.mk.injEq] at h
    obtain ⟨⟨a, u, z⟩, v⟩ := h
    apply funext
    apply (split_ring i len (fun j => x j = y j)).mpr
    have arc {k : ℕ} {j : Fin L} (first : x j = y j)
        (inner : blockInterior j k x = blockInterior j k y) :
        ∀ t : Fin (k + 1), x (Chain.offset j t.val) = y (Chain.offset j t.val) := by
      intro t
      cases t using Fin.cases with
      | zero =>
        rw [Fin.val_zero, show Chain.offset j 0 = j from Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])]
        exact first
      | succ t => exact congrFun inner t
    exact ⟨arc a u, arc z v⟩
  · simp only [Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    rw [← len, pow_add, pow_succ, pow_succ]
    ac_rfl

private theorem cut_legal_iff (i : Fin L) (len : m + 1 + (n + 1) = L) (x : Bits L) :
    Legal .periodic x ↔
      LegalBridge (x i) (x (Chain.offset i (m + 1))) (blockInterior i m x) ∧
      LegalBridge (x (Chain.offset i (m + 1))) (x i)
        (blockInterior (Chain.offset i (m + 1)) n x) := by
  have close : Chain.offset (Chain.offset i (m + 1)) (n + 1) = i := by
    rw [compose, len]
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have back := arc_legal_iff (Chain.offset i (m + 1)) n x
  rw [close] at back
  rw [back, arc_legal_iff]
  simp only [Legal, Boundary.starts, Finset.mem_univ, forall_const]
  exact split_ring i len (fun j => x j = 0 ∨ x (Chain.offset j 1) = 0)

/-- The number of completions is independent of the starting site. A
fixed legal block leaves `L - (m + 2)` free bits on the complementary
arc with endpoints reversed. -/
theorem blockCount_eq (h : m + 2 ≤ L) (i : Fin L) (a : Fin 2) (w : Bits m) (z : Fin 2) :
    blockCount i a w z =
      if LegalBridge a z w then bridgeCount (L - (m + 2)) z a else 0 := by
  let n := L - (m + 2)
  have len : m + 1 + (n + 1) = L := by unfold n; omega
  let e := Equiv.ofBijective (cut i m n) (cut_bijective i len)
  let p := fun r : (Fin 2 × Bits m × Fin 2) × Bits n =>
    (LegalBridge r.1.1 r.1.2.2 r.1.2.1 ∧ LegalBridge r.1.2.2 r.1.1 r.2) ∧ r.1 = (a, w, z)
  have dec : DecidablePred p := fun _ => by unfold p; infer_instance
  have equiv : {x : Basis .periodic L // blockLabel i m x = (a, w, z)} ≃ {r // p r} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (@Legal .periodic L)
      (fun x => (cut i m n x).1 = (a, w, z))).trans
        (Equiv.subtypeEquiv e fun x => and_congr (cut_legal_iff i len x) Iff.rfl)
  rw [blockCount, Fintype.card_congr equiv, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (a, w, z) (Finset.mem_univ _)]
  · by_cases hw : LegalBridge a z w <;> simp [hw, p, bridgeCount, n]
  · intro y _ hy
    simp [p, hy]

/-- Group a sum of local quantities according to the observed block.
This identity also holds when the block revisits sites. -/
theorem sum_blockLabel {E : Type*} [AddCommMonoid E] (i : Fin L) (m : ℕ)
    (f : Fin 2 × Bits m × Fin 2 → E) :
    (∑ x, f (blockLabel i m x)) =
      ∑ a, ∑ w, ∑ z, blockCount i a w z • f (a, w, z) := by
  rw [← Fintype.sum_fiberwise (blockLabel i m) (fun x => f (blockLabel i m x)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  let X := {x : Basis .periodic L // blockLabel i m x = (a, w, z)}
  calc
    _ = ∑ _x : X, f (a, w, z) :=
      Finset.sum_congr rfl fun x _ => congrArg f x.property
    _ = _ := by rw [Finset.sum_const, Finset.card_univ]; rfl

/-- Fixing only two sites cuts the ring into independent arcs of
`m` and `L - (m + 2)` internal sites. The two marked sites are distinct. -/
theorem card_endpoints (h : m + 2 ≤ L) (i : Fin L) (a z : Fin 2) :
    Fintype.card {x : Basis .periodic L //
      x.val i = a ∧ x.val (Chain.offset i (m + 1)) = z} =
        bridgeCount m a z * bridgeCount (L - (m + 2)) z a := by
  let f : Fin 2 × Bits m × Fin 2 → ℕ :=
    fun p => if p.1 = a ∧ p.2.2 = z then 1 else 0
  rw [Fintype.card_subtype, Finset.card_filter]
  change (∑ x, f (blockLabel i m x)) = _
  rw [sum_blockLabel, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [bridgeCount, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · by_cases e : LegalBridge a z w <;> simp [f, blockCount_eq h, e]
    intro b _ hb
    simp [f, hb]
  intro b _ hb
  simp [f, hb]

/-- A legal replacement of the interior word preserves every exterior
bit, including both endpoint bits. -/
theorem exists_blockExtension (h : m + 2 ≤ L) (i : Fin L) (x : Basis .periodic L)
    (w : Bits m) (ok : LegalBridge (x.val i) (x.val (Chain.offset i (m + 1))) w) :
    ∃ y : Basis .periodic L, blockInterior i m y.val = w ∧
      ∀ k : Fin L, (∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k) → y.val k = x.val k := by
  let n := L - (m + 2)
  have len : m + 1 + (n + 1) = L := by unfold n; omega
  let z := Chain.offset i (m + 1)
  obtain ⟨y, eq⟩ := (cut_bijective i len).surjective
    ((x.val i, w, x.val z), blockInterior z n x.val)
  simp only [cut, z, Prod.mk.injEq] at eq
  obtain ⟨⟨first, inner, last⟩, exterior⟩ := eq
  have legal : Legal .periodic y := by
    rw [cut_legal_iff i len, first, inner, last, exterior]
    exact ⟨ok, ((cut_legal_iff i len x.val).mp x.property).2⟩
  refine ⟨⟨y, legal⟩, inner, ?_⟩
  apply (split_ring i len (fun k =>
    (∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k) → y k = x.val k)).mpr
  have zero (p : Fin L) : Chain.offset p 0 = p := Fin.ext (by simp [Nat.mod_eq_of_lt p.isLt])
  constructor
  · intro k hk
    cases k using Fin.cases with
    | zero => rw [Fin.val_zero, zero]; exact first
    | succ j => exact (hk j rfl).elim
  · intro k _
    cases k using Fin.cases with
    | zero => rw [Fin.val_zero, zero]; exact last
    | succ j => exact congrFun exterior j

end Lean4QIntegrability.Blockade
