module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.HeckeSolution
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Uniform
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A signed exchange in a uniform single-ion field

For HYC1 the reference single-ion coefficient is 2(a-b)/9 for the outer
and middle diagonal signs a and b. At this value the density is a signed
permutation plus a scalar. The residual potential is incorporated by two
spectral exponentials on the first site. No restriction on the field is needed.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial (all_three standard weights)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
open Columns
open scoped Matrix

noncomputable section

theorem field_pair (v : Fin 3 → ℂ) (i j : Fin 3) :
    (Op.site (Matrix.diagonal v) (0 : Fin 2) + Op.site (Matrix.diagonal v) 1) *ᵥ pair i j =
    (v i + v j) • pair i j := by
  funext t
  conv_lhs => rw [pair, Matrix.mulVec_single_one, Matrix.col_apply]
  by_cases hi : t 0 = i <;> by_cases hj : t 1 = j <;>
    simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, hi, hj, pair_apply]

theorem field_symmetry (a b c d s : ℂ) (v : Fin 3 → ℂ) :
    Dressing.Symmetry (R a b c d s) (Matrix.diagonal v) := by
  have h : Commute (Op.site (Matrix.diagonal v) (0 : Fin 2) + Op.site (Matrix.diagonal v) 1)
      (matrix a b c d s) := by
    apply pair_ext
    apply all_three <;> apply all_three <;>
      simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
        on_pair, act, field_pair] <;> module
  intro z
  exact ((Commute.one_right _).smul_right _).add_right (h.smul_right _)

def residual (u : ℝ) : Fin 3 → ℂ := ![u, -2 * (u : ℂ), u]

theorem hermitian (u : ℝ) : (Matrix.diagonal (residual u)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp [residual]

def correction (a b : ℝ) : ℂ := -(2 * (a : ℂ) + b) / 9

theorem signed_density (p : Parameters) {t a b s h : ℝ}
    (hp : scaledAxial p t (a / 2) (s / 2) ((a + 2 * b) / 18) (s / 2) 1 h) :
    splitBond p = (t : ℂ) • (start a b a 0 s + correction a b • (1 : Bond)) +
      Dressing.half (Matrix.diagonal (residual (t * (h - 2 * (a - b) / 9)))) := by
  rw [standard p hp]
  ext u v
  have eq : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩
      funext i
      fin_cases i <;> assumption
  simp only [start, correction, matrix, Dressing.half, weights,
    Axial.Weights.bond,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, eq, smul_eq_mul]
  generalize u 0 = i, u 1 = j, v 0 = k, v 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [act, Axial.Weights.act, residual] <;> ring

private theorem sign (a : ℝ) (ha : isSign a) : (a : ℂ) ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

theorem hyc1_satisfies (p : Parameters) (hp : hyc1 p) : Satisfies (periodic.family p) := by
  obtain ⟨t, a, s, b, h, ht, ha, hs, hb, hp⟩ := hp
  have hw : Weights a b a 0 s :=
    ⟨by simpa using sign a ha, by simpa using sign b hb, by simpa using sign a ha, sign s hs⟩
  have sol := (solution hw).shift (correction a b)
  let u := t * (h - 2 * (a - b) / 9)
  refine Dressing.satisfies p sol ht _ (hermitian u) ?_ (signed_density p hp)
    ![2, 0] ![0, 2] (by decide) (by decide) ?_
  · intro z
    exact (field_symmetry a b a 0 s (residual u) z).smul_right _
  · have hn : ![2, 0] ≠ (![0, 2] : Fin 2 → Fin 3) := by decide
    simp [start, matrix, act, hn]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke
