import Lean4QIntegrability.Models.AlternatingPXP.Conditions

open Lean4QIntegrability Lean4QIntegrability.AlternatingPXP

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.s ^ 2 = p.c

theorem equivalent (p : Parameters) :
    goldenRatio p ↔ reference p :=
  Iff.rfl

end ReviewChecks
