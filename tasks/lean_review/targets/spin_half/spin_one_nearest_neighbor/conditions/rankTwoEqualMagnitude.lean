import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rank

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let a := p.K 0 0; let b := p.K 0 1; let c := p.K 0 2; let d := p.K 1 1; let e := p.K 1 2; let f := p.K 2 2; let t := a + d + f; let s := a*d + a*f + d*f - b^2 - c^2 - e^2; (∀ i j : Fin 8, p.K i j = p.K j i) ∧ (∀ i j : Fin 8, (i.val ≥ 3 ∨ j.val ≥ 3) → p.K i j = 0) ∧ a*(d*f - e^2) - b*(b*f - c*e) + c*(b*e - c*d) = 0 ∧ s ≠ 0 ∧ (t = 0 ∨ t^2 = 4*s)

theorem equivalent (p : Parameters) :
    rankTwoEqualMagnitude p ↔ reference p := by
  rw [rankTwoEqualMagnitude, symmetricBilinear_iff, and_assoc, reference]
  refine and_congr_right fun h => ?_
  rw [dipole_rank_two p h, equalMagnitudeTest_iff p h, and_assoc]
  rfl

end ReviewChecks
