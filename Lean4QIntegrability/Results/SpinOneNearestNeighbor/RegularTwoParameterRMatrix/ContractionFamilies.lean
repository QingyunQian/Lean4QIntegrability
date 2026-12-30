module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Contraction
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.GaugeDensity
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The q-weighted contraction and HYC2

For the oriented chain, the split density differs from the contraction
with its scalar part removed by a telescoping diagonal difference.
For HYC2, the middle coefficient of the contraction is an independent
sign. Both chains use the same analytic gate.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Contraction

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (splitBond splitBond_generates split_entry)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

noncomputable section

theorem realize (p : Parameters) {l : ℝ} (hl : l ≠ 0) (a b c : ℂ)
    (hac : a * c = 1) (hb : b ^ 2 = 1) {H : Bond}
    (h : Lean4QIntegrability.ReshetikhinCondition.IsBondDensity (periodic.family p) H)
    (eq : H = (l : ℂ) • (matrix a b c + (-(loop a b c / 9)) • (1 : Bond))) :
    Satisfies (periodic.family p) := by
  obtain ⟨_, sol⟩ := exists_solution a b c hac hb
  refine sol.for_density p hl (7 * loop a b c / 18) h ?_ ![0, 2] ![2, 0]
    (by decide) (by decide) ?_
  · rw [eq]
    module
  · have ne : ![0, 2] ≠ (![2, 0] : Fin 2 → Fin 3) := by decide
    have ha := left_ne_zero_of_mul_eq_one hac
    have hc := right_ne_zero_of_mul_eq_one hac
    simp [matrix, act, coeff, ha, hc, ne]

theorem oriented_density (p : Parameters) {l q : ℝ} (hq : q ≠ 0)
    (hK : p.K = orientedBlocks (-l * (q + 1 / q) / 4) (-(-l * (q + 1 / q) / 4))
      (l * (q - 1 / q) / 4) (-l * (q ^ 2 + 1 / q ^ 2) / 4) (l / 2)
      (l * (q ^ 2 - 1 / q ^ 2) / 12) (l * (q ^ 2 + 1 / q ^ 2 + 4) / 36))
    (hv : p.v = diagonalField 0 (l * (q ^ 2 + 1 / q ^ 2 - 2) / 9)) :
    splitBond p + ((l * (q ^ 2 - 1 / q ^ 2) / 6 : ℝ) : ℂ) • boundaryZ =
      (l : ℂ) • (matrix q (-1) (1 / q) +
        (-(loop q (-1) (1 / q) / 9)) • (1 : Bond)) := by
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  ext s u
  have eq : s = u ↔ s 0 = u 0 ∧ s 1 = u 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩
      funext i
      fin_cases i <;> assumption
  rw [Matrix.add_apply, Matrix.smul_apply, split_entry, boundary_entry, hK, hv,
    bondCoeff_rows, spinEntry_table]
  simp only [matrix, act, loop, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, eq]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = m
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, orientedBlocks, realBlocks, diagonalField] <;>
    fin_cases k <;> fin_cases m <;>
    norm_num [coeff] <;> ring_nf <;> norm_num [sq, Complex.I_sq] <;> field_simp <;> ring

theorem satisfies (p : Parameters) (hp : tlQ p) : Satisfies (periodic.family p) := by
  obtain ⟨l, q, hl, hq, hK, hv⟩ := hp
  exact realize p hl q (-1) (1 / q) (by simp [hq.ne']) (by norm_num)
    (diagonal_shift p _) (oriented_density p hq.ne' hK hv)

theorem hyc2_matrix (s : ℂ) (hs : s ^ 2 = 1) :
    (Weights.mk 0 1 1 0 (-s) 1).bond = matrix 1 (-s) 1 := by
  ext v u
  simp only [Weights.bond, matrix, Matrix.of_apply]
  generalize u 0 = i, u 1 = j
  fin_cases i <;> fin_cases j <;> simp [Weights.act, act, coeff, mul_ite, mul_add]
  ring_nf
  simp [hs]

theorem hyc2_satisfies (p : Parameters) (hp : hyc2 p) : Satisfies (periodic.family p) := by
  obtain ⟨l, s, hl, hs, hp⟩ := hp
  have sq : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine realize p hl 1 (-(s : ℂ)) 1 (by simp) (by rw [neg_sq, sq]) (splitBond_generates p) ?_
  have eq : weights (-1 / 2) (-s / 2) (1 / 6) (s / 2) 1 0 =
      Weights.mk 0 1 1 0 (-(s : ℂ)) 1 := by
    unfold weights
    push_cast
    congr 1 <;> ring
  rw [standard p hp, eq, hyc2_matrix _ sq, loop, neg_sq, sq]
  push_cast
  module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Contraction
