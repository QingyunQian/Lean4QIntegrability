module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.HeckeSolution
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.GaugeDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A Hecke solution for both signs of the Perk–Schultz parameter -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond split_entry)

noncomputable section

theorem oriented_density (p : Parameters) {l q : ℝ}
    (hK : p.K = orientedBlocks (-l / 2) (-l / 2) 0 (-l * (q + 1 / q) / 4) (-l / 2)
      (l * (1 / q - q) / 12) (-l * (q + 1 / q) / 12)) (hv : p.v = 0) :
    splitBond p + ((l * (q - 1 / q) / 3 : ℝ) : ℂ) • boundaryZ =
      ((-l : ℝ) : ℂ) • (start q q q (q - 1 / (q : ℂ)) 1 +
        (-((q : ℂ) + 1 / q) / 6) • (1 : Bond)) := by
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
  rw [Matrix.add_apply, Matrix.smul_apply, split_entry, boundary_entry, hK, hv,
    bondCoeff_rows, spinEntry_table]
  simp only [start, matrix, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, eq]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = m
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, orientedBlocks, realBlocks] <;>
    fin_cases k <;> fin_cases m <;>
    norm_num [act] <;> ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

theorem perk_satisfies (p : Parameters) (hp : perkSchultz p) :
    Satisfies (periodic.family p) := by
  obtain ⟨l, q, hn, hK, hv⟩ := hp
  have hl : l ≠ 0 := left_ne_zero_of_mul hn
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hn
  have h : (q : ℂ) ^ 2 = 1 + ((q : ℂ) - 1 / q) * q := by
    field_simp
    ring
  have hsol := solution (a := q) (b := q) (c := q) (d := (q : ℂ) - 1 / q) (s := 1)
    ⟨h, h, h, one_pow _⟩
  refine hsol.for_density p (neg_ne_zero.mpr hl) _ (diagonal_shift p _)
    (oriented_density p hK hv) ![2, 0] ![0, 2] (by decide) (by decide) ?_
  have ne : ![2, 0] ≠ (![0, 2] : Fin 2 → Fin 3) := by decide
  simp [start, matrix, act, ne]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke
