import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∀ i j : Fin 3, p.J i j = p.J j i

theorem equivalent (p : Parameters) : symmetricExchange p ↔ reference p := by
  exact ⟨fun h i j => h.apply j i, fun h => Matrix.IsSymm.ext fun i j => h j i⟩

end ReviewChecks
