import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∀ i j : Fin 3, p.J i j = 0

theorem equivalent (p : Parameters) : freeSpins p ↔ reference p := by
  exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => Matrix.ext h⟩

end ReviewChecks
