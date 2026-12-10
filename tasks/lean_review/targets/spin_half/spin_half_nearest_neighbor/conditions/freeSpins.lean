import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.J = 0

theorem equivalent (p : Parameters) : freeSpins p ↔ reference p := Iff.rfl

end ReviewChecks
