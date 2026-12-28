import Lean4QIntegrability.Models.RydbergBlockade4.Conditions

open Lean4QIntegrability Lean4QIntegrability.RydbergBlockade4

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.a ≠ 0 ∧ p.b = 0 ∧ p.w = 0 ∧ p.k = 0 ∧ p.a ^ 2 = p.v * (p.u + p.v)

theorem equivalent (p : Parameters) :
    rsos p ↔ reference p := by
  simp only [rsos, hardBoson, reference, and_assoc]

end ReviewChecks
