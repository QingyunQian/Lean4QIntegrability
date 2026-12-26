import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rank
import Mathlib.Tactic.Ring

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 8, p.K i j = p.K j i) ∧ (∀ i j : Fin 8, (3 ≤ i.val ∨ 3 ≤ j.val) → p.K i j = 0) ∧ (let a := p.K 0 0; let b := p.K 0 1; let c := p.K 0 2; let d := p.K 1 1; let e := p.K 1 2; let f := p.K 2 2; let t := a + d + f; let s := a*d + a*f + d*f - b^2 - c^2 - e^2; a*d*f + 2*b*c*e - a*e^2 - d*c^2 - f*b^2 = 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ t^2 ≠ 4*s)

theorem equivalent (p : Parameters) :
    rankTwoUnequalMagnitude p ↔ reference p := by
  rw [rankTwoUnequalMagnitude, symmetricBilinear_iff, and_assoc, reference]
  refine and_congr_right fun h => ?_
  have d : thirdCoeff p = p.K 0 0 * p.K 1 1 * p.K 2 2 +
      2 * p.K 0 1 * p.K 0 2 * p.K 1 2 - p.K 0 0 * p.K 1 2 ^ 2 -
      p.K 1 1 * p.K 0 2 ^ 2 - p.K 2 2 * p.K 0 1 ^ 2 := by
    unfold thirdCoeff
    ring
  rw [dipole_rank_two p h, equalMagnitudeTest_iff p h, d, and_assoc, not_or]
  rfl

end ReviewChecks
