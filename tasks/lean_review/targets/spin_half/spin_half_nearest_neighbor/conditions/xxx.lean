import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ a : ℝ, a ≠ 0 ∧ (∀ i : Fin 3, p.J i i = a) ∧ (∀ i j : Fin 3, i ≠ j → p.J i j = 0)

end ReviewChecks
