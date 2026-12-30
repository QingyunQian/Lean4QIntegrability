import Lean4QIntegrability.Models.AlternatingPXP.Conditions

open Lean4QIntegrability Lean4QIntegrability.AlternatingPXP

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => 0 < p.c ∧ 0 < p.s ∧ p.c ^ 2 - p.s ^ 2 = 1 ∧ p.s ^ 2 ≠ p.c

theorem equivalent (p : Parameters) :
    nonGolden p ↔ reference p :=
  ⟨fun h => ⟨p.c_pos, p.s_pos, p.hyperbola, h⟩, fun h => h.2.2.2⟩

end ReviewChecks
