import Lean4QIntegrability.Models.RydbergBlockade4.Conditions

open Lean4QIntegrability Lean4QIntegrability.RydbergBlockade4

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.a ≠ 0 ∧ p.b = 0 ∧ p.u = 0 ∧ p.v = 0 ∧ p.w = 0 ∧ p.k = 0

theorem equivalent (p : Parameters) :
    pxp p ↔ reference p := Iff.rfl

end ReviewChecks
