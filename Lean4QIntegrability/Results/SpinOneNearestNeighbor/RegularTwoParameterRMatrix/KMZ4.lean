module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Kmz4
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SignedField
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TwoColorSolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Uniform
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KMZ4 for every single-ion field

The `kmz4` exchange agrees with `xxc` at zero anisotropy. Its bare two-color
solution (`k = i`, `x = 0`) preserves each color count and therefore commutes
with the sum of any uniform diagonal single-site potential on a bond. Dressing
the bare solution with the single-ion field `V = -(2x/3) diag(1, -2, 1)` on the
first site produces a regular analytic two-parameter R-matrix for all real `x`.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix

noncomputable section

namespace KMZ4

private theorem raw_on_pair (a d r : ℂ) (i j : Fin 3) :
    XXC.raw a d r *ᵥ Columns.pair i j =
      (Weights.mk a a d r 0 0).act Columns.pair i j := by
  funext s
  rw [Columns.pair, Matrix.mulVec_single_one, Matrix.col_apply, XXC.raw, Weights.bond,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Weights.act, Columns.pair_apply]

private theorem raw_commute (a d r : ℂ) (v : Fin 3 → ℂ) :
    Commute (Op.site (Matrix.diagonal v) (0 : Fin 2) + Op.site (Matrix.diagonal v) 1)
      (XXC.raw a d r) := by
  apply Columns.pair_ext
  apply all_three <;> apply all_three <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
      raw_on_pair, Weights.act, Hecke.field_pair] <;> module

private theorem bare_symmetry (v : Fin 3 → ℂ) :
    Dressing.Symmetry (XXC.bare Complex.I (fun _ => 0)) (Matrix.diagonal v) := by
  intro z
  rw [XXC.bare, XXC.R]
  exact (Commute.one_right _).add_right (raw_commute _ _ _ v)

private theorem density (p : Parameters) (x : ℝ)
    (hp : scaledAxial p 1 0 (-1 / 2) 0 (-1 / 2) 0 (-2 * x / 3)) :
    splitBond p = ((-1 : ℝ) : ℂ) • XXC.raw 0 0 1 +
      Dressing.half (Matrix.diagonal (Hecke.residual (-2 * x / 3))) := by
  rw [standard p hp]
  ext u v
  have eq : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩
      funext i
      fin_cases i <;> assumption
  simp only [XXC.raw, Dressing.half, weights, Weights.bond, Op.site, Op.tensor_apply,
    Fin.prod_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    eq, smul_eq_mul]
  generalize u 0 = i, u 1 = j, v 0 = k, v 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Weights.act, Hecke.residual] <;> ring

private theorem move : XXC.raw 0 0 1 ![1, 0] ![0, 1] ≠ 0 := by
  simp [XXC.raw, Weights.bond, Weights.act]

theorem satisfies (p : Parameters) (hp : kmz4 p) : Satisfies (periodic.family p) := by
  obtain ⟨x, hK, hv⟩ := hp
  have h : scaledAxial p 1 0 (-1 / 2) 0 (-1 / 2) 0 (-2 * x / 3) := by
    refine ⟨by rw [hK, axialExchange]; simp, by rw [hv]; simp [diagonalField], ?_⟩
    intro i hi
    rw [hv]
    fin_cases i <;> first | rfl | contradiction
  have hsol : Solution (XXC.bare Complex.I (fun _ => 0)) (XXC.raw 0 0 1) :=
    XXC.solution Complex.I (fun _ => 0) (by rintro (_ | _) <;> simp)
  exact Dressing.satisfies p hsol (J := -1) (by norm_num)
    (Matrix.diagonal (Hecke.residual (-2 * x / 3))) (Hecke.hermitian _)
    (bare_symmetry _) (density p x h) ![1, 0] ![0, 1] (by decide) (by decide) move

end KMZ4

public theorem periodicKMZ4 : Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.kmz4 where
  nonempty := ⟨⟨Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, 0, 0, -1 / 2, -1 / 2], 0⟩, 0, rfl,
    by funext i; fin_cases i <;> norm_num [diagonalField]⟩
  applicable p _ := applicable p
  satisfies := KMZ4.satisfies

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
