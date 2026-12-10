import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∃ i j : Fin 3, p.J i j ≠ p.J j i) ∧ ∃ n : Fin 3 → ℝ, (∃ k : Fin 3, n k ≠ 0) ∧ (∀ i : Fin 3, p.J i 0 * n 0 + p.J i 1 * n 1 + p.J i 2 * n 2 = 0) ∧ (∀ i : Fin 3, p.J 0 i * n 0 + p.J 1 i * n 1 + p.J 2 i * n 2 = 0) ∧ (∃ c : ℝ, ∀ i : Fin 3, p.b i = c * n i)

theorem equivalent (p : Parameters) :
    chiralPlanarNormalField p ↔ reference p := by
  unfold chiralPlanarNormalField nonsymmetricExchange symmetricExchange reference
  have skew : (¬ p.J.IsSymm) ↔ ∃ i j, p.J i j ≠ p.J j i := by
    rw [symmetric_iff_entries]
    push Not
    rfl
  rw [skew]
  simp [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end ReviewChecks
