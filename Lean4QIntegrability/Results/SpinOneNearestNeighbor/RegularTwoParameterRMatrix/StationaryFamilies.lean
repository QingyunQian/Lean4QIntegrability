module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Hyc3
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Hyc4
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Hyc5
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.StationarySolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SplitSolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Periodic HYC3, HYC4 and HYC5 from polynomial braids -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

noncomputable section

namespace Stationary

private theorem unit_scale (a b c d e h : ℝ) :
    scaledAxial ⟨axialExchange a b c d e, diagonalField 0 h⟩ 1 a b c d e h := by
  refine ⟨by simp, by simp [diagonalField], ?_⟩
  intro i hi
  fin_cases i <;> first | rfl | contradiction

theorem realize (p : Parameters) {t a b c d e h : ℝ} (ht : t ≠ 0)
    (hp : scaledAxial p t a b c d e h) (D : Vertex) (shift : ℂ) {M : ℂ → Bond}
    (sol : Solution M D.matrix) (hne : D.e ≠ 0)
    (eq : weights a b c d e h = Weights.mk (D.a - D.l) (D.b - D.l) (D.d - D.l) D.r D.q D.e)
    (sc : -2 * (c : ℂ) - h / 2 = D.l + shift) : Satisfies (periodic.family p) := by
  refine sol.for_split p ht shift ?_ ![2, 0] ![0, 2] (by decide) (by decide) ?_
  · rw [standard p hp, eq, sc, Vertex.matrix]
    module
  · have ne : ![2, 0] ≠ (![0, 2] : Fin 2 → Fin 3) := by decide
    simp [Vertex.matrix, Weights.bond, Weights.act, ne, hne]

theorem squared (s : ℝ) (hs : isSign s) : (s : ℂ) ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

end Stationary

open Stationary

public theorem periodicHYC3 :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.hyc3 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := applicable p
  satisfies p hp := by
    obtain ⟨t, s, ht, hs, h⟩ := hp
    refine realize p ht h (start₃ s) (1 / 3) (solution₃ s (squared s hs)) one_ne_zero ?_ ?_
    · unfold weights start₃
      push_cast
      congr 1 <;> ring
    · norm_num [start₃]

public theorem periodicHYC5 :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.hyc5 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := applicable p
  satisfies p hp := by
    obtain ⟨t, s, ht, hs, h⟩ := hp
    let r : ℂ := -(s : ℂ) * Real.sqrt 2
    have hr : r ^ 2 = 2 := by
      rw [show r = -(s : ℂ) * Real.sqrt 2 from rfl, mul_pow, neg_sq, squared s hs,
        ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    refine realize p ht h (start₅ r) (-5 / 72) (solution₅ r hr) one_ne_zero ?_ ?_
    · unfold weights start₅ r
      push_cast
      congr 1 <;> ring
    · norm_num [start₅]

public theorem periodicHYC4 :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.hyc4 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := applicable p
  satisfies p hp := by
    obtain ⟨t, s, ht, hs, h⟩ := hp
    let φ := (1 + Real.sqrt 5) / 2
    have pos : 0 < φ := by unfold φ; positivity
    have golden : φ ^ 2 = φ + 1 := by
      unfold φ
      linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
    have field : (φ - 3) / (18 * φ) = (4 - 3 * φ) / 18 := by
      rw [div_eq_iff (by positivity)]
      linear_combination 3 * golden
    have g : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast golden
    let r : ℂ := s * (Real.sqrt φ : ℂ) * ((φ : ℂ) - 1)
    have hr : r ^ 2 = (φ : ℂ) - 1 := by
      unfold r
      rw [mul_pow, mul_pow, squared s hs, ← Complex.ofReal_pow, Real.sq_sqrt pos.le]
      linear_combination ((φ : ℂ) - 1) * g
    have h₁ : r * φ = s * (Real.sqrt φ : ℂ) := by
      unfold r
      linear_combination (s : ℂ) * (Real.sqrt φ : ℂ) * g
    have h₂ : r ^ 2 * φ = 1 := by rw [hr]; linear_combination g
    have h₄ : r ^ 4 = 1 - r ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr]
      linear_combination g
    have h₅ : r ^ 4 * φ = (φ : ℂ) - 1 := by rw [h₄]; linear_combination -h₂
    change scaledAxial p t (-(φ + 1) / 2) (s * Real.sqrt φ / 2) ((1 + 3 * φ) / 18)
      (-s * Real.sqrt φ / 2) 1 ((φ - 3) / (18 * φ)) at h
    rw [field] at h
    refine realize p ht h (start₄ r φ) ((14 - 9 * φ) / 18) (solution₄ r φ h₄)
      (ne_of_eq_of_ne h₂ one_ne_zero) ?_ ?_
    · unfold weights start₄
      push_cast
      simp only [neg_mul, h₁, h₂, h₅]
      congr 1 <;> ring
    · unfold start₄
      push_cast
      rw [h₂]
      ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
