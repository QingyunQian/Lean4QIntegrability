import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (a c : ℝ) (u : Fin 3 → ℝ), u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 ∧ a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧ (∀ i, p.J i i = a + (c - a) * u i * u i) ∧ (∀ i j, i ≠ j → p.J i j = (c - a) * u i * u j) ∧ (∃ i j, p.b i * u j ≠ p.b j * u i)

end ReviewChecks
