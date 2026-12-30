module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # From the eight spin-one generators to the six axial weights -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

open Lean4QIntegrability.SpinOneNearestNeighbor

noncomputable section

/-- At unit overall coupling, subtract the common diagonal entry `-2c-h/2`.
The two off-diagonal amplitudes are the sum and difference of the dipole and
quadrupole couplings in the planes rotating with one unit of magnetization. -/
def weights (a b c d e h : ℝ) : Weights :=
  ⟨a + 3 * (c : ℂ) + 3 * h / 2, -(a : ℂ) + 3 * c + 3 * h / 2, 6 * (c : ℂ) - 3 * h / 2,
    (b : ℂ) + d, (b : ℂ) - d, e⟩

theorem standard (p : Parameters) {t a b c d e h : ℝ} (hp : scaledAxial p t a b c d e h) :
    splitBond p = (t : ℂ) • (weights a b c d e h).bond +
      ((t : ℂ) * (-2 * c - h / 2)) • (1 : Two) := by
  obtain ⟨hK, h4, hoff⟩ := hp
  have hv : p.v = diagonalField 0 (t * h) := by
    funext i
    by_cases hi : i = 4
    · subst i; exact h4
    rw [hoff i hi]
    fin_cases i <;> first | rfl | contradiction
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s u
  have eq : s = u ↔ s 0 = u 0 ∧ s 1 = u 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩
      funext i
      fin_cases i <;> assumption
  rw [split_entry, hK, hv, bondCoeff_rows, spinEntry_table]
  simp only [Weights.bond, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, eq]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, axialExchange, diagonalField, Matrix.diagonal_apply] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [weights, Weights.act] <;> ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
