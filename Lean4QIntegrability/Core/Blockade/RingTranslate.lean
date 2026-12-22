module

public import Lean4QIntegrability.Core.Blockade.RingSum
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Finite rotations of compressed operators on a periodic chain -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L k : ℕ} [NeZero L]

omit [NeZero L] in
private theorem offset_add_left (i j : Fin L) (n : ℕ) :
    Chain.offset (i + j) n = i + Chain.offset j n := by
  apply Fin.ext
  simp [Fin.add_def, Nat.add_assoc]

/-- Pull a physical basis label back by any cyclic displacement. -/
def rotateBasis (i : Fin L) : Equiv.Perm (Basis .periodic L) := by
  let pull (s : Fin L) (x : Basis .periodic L) : Basis .periodic L :=
    ⟨fun j => x.val (s + j), fun j _ => by
      simpa only [offset_add_left] using x.property (s + j) (Finset.mem_univ _)⟩
  refine ⟨pull i, pull (-i), ?_, ?_⟩
  all_goals
    intro x
    apply Subtype.ext
    funext j
    simp [pull]

theorem rotateBasis_apply (i j : Fin L) (x : Basis .periodic L) :
    (rotateBasis i x).val j = x.val (i + j) := rfl

/-- Translate an operator's support by `i`. -/
def ringTranslate (i : Fin L) : Phys .periodic L →ₗ[ℂ] Phys .periodic L where
  toFun A := A.submatrix (rotateBasis i) (rotateBasis i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ringTranslate_apply (i : Fin L) (A : Phys .periodic L) (x y : Basis .periodic L) :
    ringTranslate i A x y = A (rotateBasis i x) (rotateBasis i y) := rfl

theorem ringTranslate_one (i : Fin L) : ringTranslate i 1 = 1 := by
  ext x y
  simp [ringTranslate_apply, Matrix.one_apply]

theorem ringTranslate_mul (i : Fin L) (A B : Phys .periodic L) :
    ringTranslate i (A * B) = ringTranslate i A * ringTranslate i B := by
  apply Matrix.ext
  intro x y
  rw [ringTranslate_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (rotateBasis i) (fun z =>
    A (rotateBasis i x) z * B z (rotateBasis i y))).symm

theorem ringTranslate_embed (h : k ≤ L) (i j : Fin L) (D : Op (Fin 2) (Fin k)) :
    ringTranslate i (compress .periodic L (Op.embed (Chain.shift j h) D)) =
      compress .periodic L (Op.embed (Chain.shift (i + j) h) D) := by
  apply Matrix.ext
  intro x y
  have comp (z : Basis .periodic L) :
      (rotateBasis i z).val ∘ Chain.shift j h = z.val ∘ Chain.shift (i + j) h := by
    funext a
    simp [rotateBasis_apply, offset_add_left]
  have same : (∀ u, (∀ a, Chain.shift j h a ≠ u) →
      (rotateBasis i x).val u = (rotateBasis i y).val u) ↔
      ∀ v, (∀ a, Chain.shift (i + j) h a ≠ v) → x.val v = y.val v := by
    constructor
    · intro agree v outside
      obtain ⟨u, rfl⟩ := (Equiv.addLeft i).surjective v
      apply agree u
      intro a eq
      exact outside a (by simpa [offset_add_left] using congrArg (i + ·) eq)
    intro agree u outside
    apply agree (i + u)
    intro a eq
    apply outside a
    simpa [offset_add_left] using eq
  simp only [ringTranslate_apply, compress_apply, Op.embed_apply, comp, same]
  split_ifs <;> rfl

theorem ringTranslate_ringSum (h : k ≤ L) (i : Fin L) (D : Op (Fin 2) (Fin k)) :
    ringTranslate i (ringSum h D) = ringSum h D := by
  simp only [ringSum, Chain.translationSum, Boundary.starts, map_sum, ringTranslate_embed]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j =>
    compress .periodic L (Op.embed (Chain.shift j h) D))

end
end Lean4QIntegrability.Blockade
