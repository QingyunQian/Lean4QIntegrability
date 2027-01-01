import Lean4QIntegrability.Models.AlternatingPXP.Conditions

open Lean4QIntegrability Lean4QIntegrability.AlternatingPXP

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => 0 < p.c ∧ 0 < p.s ∧ p.c ^ 2 - p.s ^ 2 = 1

theorem equivalent (p : Parameters) :
    all p ↔ reference p :=
  ⟨fun _ => p.valid, fun _ => True.intro⟩

end ReviewChecks
