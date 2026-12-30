module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Xxc
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SplitSolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TwoColorSolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# XXC for all real anisotropies

The spectral variable is `-iℓ(u-v)`. Splitting the uniform field gives
diagonal entries `-x` on pairs of the same color and an exchange amplitude
`-1` on mixed pairs, up to the overall scale and a scalar shift.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

noncomputable section

namespace XXC

private theorem density (p : Parameters) (l x : ℝ)
    (hp : scaledAxial p l 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9)) :
    splitBond p = ((-l : ℝ) : ℂ) •
      (raw x x 1 + (-5 * (x : ℂ) / 9) • (1 : Bond)) := by
  have he : weights 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9) =
      Weights.mk (-(x : ℂ)) (-(x : ℂ)) (-(x : ℂ)) (-1) 0 0 := by
    unfold weights
    push_cast
    congr 1 <;> ring
  rw [standard p hp, he]
  change (l : ℂ) • raw (-(x : ℂ)) (-(x : ℂ)) (-1) + _ = _
  rw [linear, linear (x : ℂ) (x : ℂ) 1]
  push_cast
  module

private theorem move (x : ℂ) : raw x x 1 ![1, 0] ![0, 1] ≠ 0 := by
  simp [raw, Weights.bond, Weights.act]

theorem satisfies (p : Parameters) (hp : xxc p) : Satisfies (periodic.family p) := by
  obtain ⟨l, x, hl, hK, hv⟩ := hp
  have h : scaledAxial p l 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9) := by
    have eq : l * (-2 * x / 9) = -2 * l * x / 9 := by ring
    have half : l * (-1 / 2) = -l / 2 := by ring
    refine ⟨by rw [hK, axialExchange, eq, half]; simp, by rw [hv, eq]; rfl, ?_⟩
    intro i hi
    rw [hv]
    fin_cases i <;> first | rfl | contradiction
  obtain ⟨M, hM⟩ := exists_solution (fun _ => (x : ℂ)) rfl
  exact hM.for_split p (neg_ne_zero.mpr hl) _ (density p l x h) ![1, 0] ![0, 1]
    (by decide) (by decide) (move x)

end XXC

public theorem periodicXXC : Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.xxc where
  nonempty := ⟨⟨Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, 0, 0, -1 / 2, -1 / 2], 0⟩, 1, 0, one_ne_zero,
    by norm_num, by funext i; fin_cases i <;> norm_num [diagonalField]⟩
  applicable p _ := applicable p
  satisfies := XXC.satisfies

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
