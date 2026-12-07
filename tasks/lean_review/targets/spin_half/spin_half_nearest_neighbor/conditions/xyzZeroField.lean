import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (∀ i : Fin 3, p.b i = 0) ∧ (let eig := fun (t : ℝ) => ∃ v : Fin 3 → ℝ, (∃ i : Fin 3, v i ≠ 0) ∧ (∀ i : Fin 3, p.J i 0 * v 0 + p.J i 1 * v 1 + p.J i 2 * v 2 = t * v i); ∃ a b c : ℝ, a < b ∧ b < c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ eig a ∧ eig b ∧ eig c)

end ReviewChecks
