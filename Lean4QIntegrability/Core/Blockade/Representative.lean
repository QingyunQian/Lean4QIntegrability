module

public import Lean4QIntegrability.Core.Blockade.Locality

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary}

/- A k-site block on the ring has a representative preserving the blockade once
we include one neighbour at either end. The argument concerns each local term
separately. It does not lift a physical commutation relation to the full space. -/

variable {k : ℕ}

private theorem offset_add (j : Fin L) (m n : ℕ) :
    Chain.offset (Chain.offset j m) n = Chain.offset j (m + n) := by
  ext
  simp only [Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc]

private theorem offset_cancel {i j : Fin L} (h : Chain.offset i 1 = Chain.offset j 1) :
    i = j := by
  have e (x : Fin L) : Chain.offset (Chain.offset x 1) (L - 1) = x := by
    rw [offset_add, Nat.add_sub_of_le x.pos]
    ext
    simp [Nat.mod_eq_of_lt x.isLt]
  exact (e i).symm.trans ((congrArg (fun x => Chain.offset x (L - 1)) h).trans (e j))

/-- The product of the blockade constraints on the k+1 bonds in the enlarged
block j, …, j+k+1. Its two endpoints lie outside the original k sites. -/
def guardProjector (j : Fin L) (h : k + 2 ≤ L) : Op (Fin 2) (Fin L) :=
  Op.embed (Chain.shift j h) (projector .openFree (k + 2))

theorem guardProjector_eq_diagonal (j : Fin L) (h : k + 2 ≤ L) :
    guardProjector j h = Matrix.diagonal fun x : Bits L =>
      if Legal .openFree (x ∘ Chain.shift j h) then 1 else 0 := by
  ext x y
  rw [guardProjector, Op.embed_apply, projector_eq_diagonal, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  by_cases he : x = y
  · subst y
    simp
  rw [ite_eq_right he]
  split
  · rename_i off
    apply ite_eq_right
    intro on
    apply he
    funext i
    by_cases hi : ∃ a, Chain.shift j h a = i
    · obtain ⟨a, rfl⟩ := hi
      exact congrFun on a
    · exact off i (not_exists.mp hi)
  · rfl

private theorem segment_edge (j : Fin L) (h : k + 2 ≤ L) {x : Bits L}
    (hx : Legal .openFree (x ∘ Chain.shift j h)) {a : ℕ} (ha : a ≤ k) :
    x (Chain.offset j a) = 0 ∨ x (Chain.offset (Chain.offset j a) 1) = 0 := by
  let i : Fin (k + 2) := ⟨a, by omega⟩
  have hi : i ∈ Boundary.openFree.starts (k + 2) 2 := by
    simp [i, Boundary.starts, ha]
  have lt : a + 1 < k + 2 := by omega
  simpa only [Function.comp_apply, Chain.shift_apply, Chain.offset_val, i,
    Nat.mod_eq_of_lt lt, offset_add] using hx i hi

private theorem legal_segment (j : Fin L) (h : k + 2 ≤ L) {x : Bits L}
    (hx : Legal .periodic x) : Legal .openFree (x ∘ Chain.shift j h) := by
  intro i hi
  have lt : i.val + 1 < k + 2 := by
    simp only [Boundary.starts, Finset.mem_filter] at hi
    omega
  simpa only [Function.comp_apply, Chain.shift_apply, Chain.offset_val,
    Nat.mod_eq_of_lt lt, offset_add] using hx (Chain.offset j i.val) (Finset.mem_univ _)

private theorem legal_replacement (j : Fin L) (h : k + 2 ≤ L) {x y : Bits L}
    (hx : Legal .periodic x) (hy : Legal .openFree (y ∘ Chain.shift j h))
    (off : ∀ i : Fin L, (∀ a : Fin k, Chain.offset (Chain.offset j 1) a.val ≠ i) →
      x i = y i) : Legal .periodic y := by
  intro i _
  by_cases touched : ∃ a : Fin k, Chain.offset (Chain.offset j 1) a.val = i ∨
      Chain.offset (Chain.offset j 1) a.val = Chain.offset i 1
  · obtain ⟨a, ha | ha⟩ := touched
    · rw [offset_add, Nat.add_comm] at ha
      rw [← ha]
      exact segment_edge j h hy (by omega)
    · rw [offset_add, Nat.add_comm, ← offset_add] at ha
      rw [← offset_cancel ha]
      exact segment_edge j h hy (by omega)
  · rw [← off i (fun a e => touched ⟨a, .inl e⟩),
      ← off _ (fun a e => touched ⟨a, .inr e⟩)]
    exact hx i (Finset.mem_univ _)

/-- A full-space representative of the term A on j+1, …, j+k. -/
def guardedBlock (j : Fin L) (h : k + 2 ≤ L) (A : Op (Fin 2) (Fin k)) :
    Op (Fin 2) (Fin L) :=
  guardProjector j h * Op.embed (Chain.shift (Chain.offset j 1) (by omega : k ≤ L)) A *
    guardProjector j h

theorem compress_guardedBlock (j : Fin L) (h : k + 2 ≤ L) (A : Op (Fin 2) (Fin k)) :
    compress .periodic L (guardedBlock j h A) =
      compress .periodic L (Op.embed (Chain.shift (Chain.offset j 1) (by omega : k ≤ L)) A) := by
  ext x y
  rw [compress_apply, compress_apply, guardedBlock, guardProjector_eq_diagonal,
    Matrix.mul_diagonal, Matrix.diagonal_mul, ite_eq_left (legal_segment j h x.property),
    ite_eq_left (legal_segment j h y.property), one_mul, mul_one]

theorem guardedBlock_commute (j : Fin L) (h : k + 2 ≤ L) (A : Op (Fin 2) (Fin k)) :
    Commute (guardedBlock j h A) (projector .periodic L) := by
  rw [commute_iff_eq, projector_eq_diagonal]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, guardedBlock, guardProjector_eq_diagonal,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Op.embed_apply]
  by_cases hx : Legal .openFree (x ∘ Chain.shift j h)
  swap
  · rw [ite_eq_right hx]
    simp
  by_cases hy : Legal .openFree (y ∘ Chain.shift j h)
  swap
  · rw [ite_eq_right hy]
    simp
  rw [ite_eq_left hx, ite_eq_left hy, one_mul, mul_one]
  split
  · rename_i off
    have he : Legal .periodic x ↔ Legal .periodic y :=
      ⟨fun e => legal_replacement j h e hy off,
       fun e => legal_replacement j h e hx (fun i hi => (off i hi).symm)⟩
    simp only [he, mul_comm]
  · simp

/-- The enlarged support is witnessed by a single (k+2)-site matrix. -/
theorem guardedBlock_supported (j : Fin L) (h : k + 2 ≤ L) (A : Op (Fin 2) (Fin k)) :
    ∃ B : Op (Fin 2) (Fin (k + 2)), guardedBlock j h A = Op.embed (Chain.shift j h) B := by
  let e : Fin k ↪ Fin (k + 2) :=
    ⟨fun a => ⟨1 + a.val, by omega⟩, fun a b hab => Fin.ext (Nat.add_left_cancel
      (congrArg Fin.val hab))⟩
  have he : e.trans (Chain.shift j h) = Chain.shift (Chain.offset j 1) (by omega : k ≤ L) := by
    ext a
    exact congrArg Fin.val (offset_add j 1 a.val).symm
  refine ⟨projector .openFree (k + 2) * Op.embed e A * projector .openFree (k + 2), ?_⟩
  rw [Op.embed_mul, Op.embed_mul, Op.embed_embed, he]
  rfl

/-- A representative commuting with the blockade projector preserves the physical
subspace, as required by the compression rule for products. -/
theorem preserves_of_commute {A : Op (Fin 2) (Fin L)} (h : Commute A (projector b L)) :
    Preserves b A := by
  rw [Preserves, ← Matrix.mul_assoc, h.symm.eq, Matrix.mul_assoc, projector,
    Matrix.mul_assoc (inclusion b L), inclusion_isometry, Matrix.mul_one]

/-- Arbitrary position-dependent sums enjoy the same two-site overhead. Each term
is guarded on its own support before the representatives are combined. -/
theorem exists_representative (h : k + 2 ≤ L) {Q : Phys .periodic L}
    (hQ : Q ∈ localSpace .periodic L k) :
    ∃ A ∈ Chain.rangeLE (Fin 2) .periodic L (k + 2),
      Commute A (projector .periodic L) ∧ compress .periodic L A = Q := by
  obtain ⟨A, hA, rfl⟩ := hQ
  rw [Chain.rangeLE] at hA
  induction hA using Submodule.span_induction with
  | mem A ha =>
    rcases ha with ha | ⟨m, _, hm, i, _, B, rfl⟩
    · exact ⟨1, Chain.one_mem_rangeLE, Commute.one_left _, by rw [Set.mem_singleton_iff.mp ha]⟩
    · let j := Chain.offset i (L - 1)
      have hj : Chain.offset j 1 = i := by
        unfold j
        rw [offset_add, Nat.sub_add_cancel i.pos]
        ext
        simp [Nat.mod_eq_of_lt i.isLt]
      have hm' : m + 2 ≤ L := by omega
      refine ⟨guardedBlock j hm' B, ?_, guardedBlock_commute j hm' B, ?_⟩
      · obtain ⟨D, hd⟩ := guardedBlock_supported j hm' B
        rw [hd]
        exact Chain.embed_shift_mem_rangeLE hm' (by omega) (Finset.mem_univ _) D
      · rw [compress_guardedBlock, hj]
  | zero => exact ⟨0, Submodule.zero_mem _, Commute.zero_left _, rfl⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨X, hx, cx, ex⟩ := h₁
    obtain ⟨Y, hy, cy, ey⟩ := h₂
    exact ⟨X + Y, Submodule.add_mem _ hx hy, cx.add_left cy,
      by rw [map_add, map_add, ex, ey]⟩
  | smul c _ _ hx =>
    obtain ⟨X, hX, cX, eX⟩ := hx
    exact ⟨c • X, Submodule.smul_mem _ c hX, cX.smul_left c,
      by rw [map_smul, map_smul, eX]⟩

end
end Lean4QIntegrability.Blockade
