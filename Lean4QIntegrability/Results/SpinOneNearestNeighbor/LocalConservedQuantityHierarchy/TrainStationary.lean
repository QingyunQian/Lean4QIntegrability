module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainThree
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainFour
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainFive
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Stationary rows for HYC3, HYC4 and HYC5
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (splitBond splitBond_generates)
open Lean4QIntegrability.LocalConservedQuantityHierarchy (Satisfies)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open Stationary

theorem stationary (p : Parameters) {t a b c d e h : ℝ}
    (hp : scaledAxial p t a b c d e h) (D : Vertex) (shift : ℂ) (sol : Realization D)
    (hne : D.q ≠ 0)
    (eq : weights a b c d e h = Weights.mk (D.a - D.l) (D.b - D.l) (D.d - D.l) D.r D.q D.e)
    (sc : -2 * (c : ℂ) - h / 2 = D.l + shift) : Satisfies (periodic.family p) := by
  refine sol.hierarchy (Or.inr hne) p (splitBond_generates p) t shift ?_
  rw [standard p hp, eq, sc, Vertex.matrix]
  module

theorem squared (s : ℝ) (hs : isSign s) : (s : ℂ) ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem hyc3_family (p : Parameters) (hp : hyc3 p) : Satisfies (periodic.family p) := by
  obtain ⟨t, s, -, hs, h⟩ := hp
  have ne : (s : ℂ) ≠ 0 := by intro e; simpa [e] using squared s hs
  refine stationary p h (start₃ s) (1 / 3) (realize₃ s (squared s hs) (by simp))
    ne ?_ ?_
  · unfold weights start₃
    push_cast
    congr 1 <;> ring
  · norm_num [start₃]

theorem hyc5_family (p : Parameters) (hp : hyc5 p) : Satisfies (periodic.family p) := by
  obtain ⟨t, s, -, hs, h⟩ := hp
  let r : ℂ := -(s : ℂ) * Real.sqrt 2
  have hr : r ^ 2 = 2 := by
    rw [show r = -(s : ℂ) * Real.sqrt 2 from rfl, mul_pow, neg_sq, squared s hs,
      ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ne : r ≠ 0 := by intro e; norm_num [e] at hr
  refine stationary p h (start₅ r) (-5 / 72) (realize₅ r hr (by simp [r]))
    (div_ne_zero ne (by norm_num)) ?_ ?_
  · unfold weights start₅ r
    push_cast
    congr 1 <;> ring
  · norm_num [start₅]

theorem hyc4_family (p : Parameters) (hp : hyc4 p) : Satisfies (periodic.family p) := by
  obtain ⟨t, s, -, hs, h⟩ := hp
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
  refine stationary p h (start₄ r φ) ((14 - 9 * φ) / 18) (realize₄ r h₄
    (by simp [r, mul_comm, mul_left_comm]) φ (by exact_mod_cast pos.ne'))
    (mul_ne_zero (show r ≠ 0 by intro e; simp [e] at h₂) (by exact_mod_cast pos.ne')) ?_ ?_
  · unfold weights start₄
    push_cast
    simp only [neg_mul, h₁, h₂, h₅]
    congr 1 <;> ring
  · unfold start₄
    push_cast
    rw [h₂]
    ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
