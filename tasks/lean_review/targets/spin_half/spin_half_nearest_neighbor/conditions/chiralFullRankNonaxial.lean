import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∃ i j : Fin 3, p.J i j ≠ p.J j i) ∧ (p.J 0 0 * (p.J 1 1 * p.J 2 2 - p.J 1 2 * p.J 2 1) - p.J 0 1 * (p.J 1 0 * p.J 2 2 - p.J 1 2 * p.J 2 0) + p.J 0 2 * (p.J 1 0 * p.J 2 1 - p.J 1 1 * p.J 2 0) ≠ 0) ∧ ((∃ i j : Fin 3, p.J i 0 * p.J j 0 + p.J i 1 * p.J j 1 + p.J i 2 * p.J j 2 ≠ p.J 0 i * p.J 0 j + p.J 1 i * p.J 1 j + p.J 2 i * p.J 2 j) ∨ (∃ i : Fin 3, (p.J i 0 - p.J 0 i) * p.b 0 + (p.J i 1 - p.J 1 i) * p.b 1 + (p.J i 2 - p.J 2 i) * p.b 2 ≠ 0))

theorem equivalent (p : Parameters) :
    chiralFullRankNonaxial p ↔ reference p := by
  unfold chiralFullRankNonaxial nonsymmetricExchange symmetricExchange reference
  have skew : (¬ p.J.IsSymm) ↔ ∃ i j, p.J i j ≠ p.J j i := by
    rw [symmetric_iff_entries]
    push Not
    rfl
  rw [skew, det_by_first_row]
  simp only [ne_eq]
  rw [← Matrix.ext_iff]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, funext_iff]

end ReviewChecks
