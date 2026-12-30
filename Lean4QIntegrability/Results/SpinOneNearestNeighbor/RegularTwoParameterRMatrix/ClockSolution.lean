module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Clock
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Blocked
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SplitSolution
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # An entire four-gate solution at the self-dual clock coupling -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Clock

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond split_entry)

noncomputable section

def start := TL.derivative field interaction 3

theorem density (p : Parameters) {t : ℝ} (hK : p.K = (-t) • clockSymm)
    (hv : p.v = diagonalField 0 t) :
    splitBond p = ((-t / 2 : ℝ) : ℂ) • (start + (2 : ℂ) • (1 : Bond)) := by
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
  simp only [start, TL.derivative, interaction, cycle, act, Op.site, Op.tensor_apply,
    Fin.prod_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, eq, field]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, clockSymm, clockP, clockQ, Matrix.vecMulVec,
      diagonalField, Matrix.smul_apply, spinAmplitude_inv, div_eq_mul_inv] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [up, down, spinAmplitude_inv, div_eq_mul_inv] <;>
    ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

theorem exists_solution : ∃ M : ℂ → Bond, Solution M start := by
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq ((3 / 2 : ℂ) ^ 2 - 3) (by decide : 0 < 2)
  exact ⟨_, TL.solution (V := field) (A := interaction) (neighbors 0) (neighbors 1)
    (commute 1 1 1 1 1 1) hk⟩

theorem satisfies (p : Parameters) (hp : potts p) : Satisfies (periodic.family p) := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  obtain ⟨_, sol⟩ := exists_solution
  have hn : -t / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht) two_ne_zero
  refine sol.for_split p hn 2 (density p hK hv) ![1, 2] ![0, 0] (by decide) (by decide) ?_
  have hne : (![1, 2] : Fin 2 → Fin 3) ≠ ![0, 0] := by decide
  norm_num [start, TL.derivative, interaction, cycle, act, up, down, Op.site, Op.tensor_apply,
    field, Fin.prod_univ_two, hne]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Clock
