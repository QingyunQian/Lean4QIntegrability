import Lean4QIntegrability.Models.RydbergBlockade4.Conditions

open Lean4QIntegrability Lean4QIntegrability.RydbergBlockade4

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => True

theorem equivalent (p : Parameters) :
    all p ↔ reference p := Iff.rfl

end ReviewChecks
