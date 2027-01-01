module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialCriterion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Bilinear–biquadratic exchange with single-ion anisotropy

The coordinate convention is the model's `blbqExchange x y` and the
coefficient of the fifth generator (index 4). The sum of the first and sixth cubics isolates
the field unless the one-level exchange vanishes. The second cubic handles
that exceptional case. With zero field the fourth cubic gives the three
possible lines, and all three satisfy every equation.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition
open Weights

noncomputable section

def bilinear (x y h : ℂ) : Weights :=
  ⟨x + y + 3 * h / 2, -x + y + 3 * h / 2, 2 * y - 3 * h / 2, x + y, x - y, 2 * y⟩

theorem bilinear_iff (x y h : ℂ) :
    (bilinear x y h).Vanish ↔
      (x = 0 ∧ y = 0) ∨ (h = 0 ∧ (x = y ∨ x = -y ∨ x = -3 * y)) := by
  simp only [bilinear, Vanish, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉]
  constructor
  · rintro ⟨one, two, -, four, -, six, -, -, -⟩
    have hh : h * (x + y) ^ 2 = 0 := by linear_combination (one + six) / 3
    by_cases hz : h = 0
    · subst h
      right
      refine ⟨rfl, ?_⟩
      have f : (x - y) * ((x + y) * (x + 3 * y)) = 0 := by linear_combination four
      simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul] using f
    · have e : x = -y := by simpa [hz, add_eq_zero_iff_eq_neg] using hh
      subst x
      have g : h * y ^ 2 = 0 := by linear_combination -two / 24
      have hy : y = 0 := by simpa [hz] using g
      exact Or.inl ⟨by rw [hy, neg_zero], hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, eq | eq | eq⟩)
    all_goals try subst x
    all_goals repeat' apply And.intro
    all_goals ring

/-- Exact criterion for the entire real `blbqD` parameter space.
This is a statement about the ordinary local commutator test only. -/
theorem blbqD_iff (p : Parameters) {x y : ℝ} (hK : p.K = blbqExchange x y) (hv : onlyV5 p) :
    Satisfies (periodic.family p) ↔
      (x = 0 ∧ y = 0) ∨ (p.v 4 = 0 ∧ (x = y ∨ x = -y ∨ x = -3 * y)) := by
  have hx : p.K = axialExchange x x (y / 3) y (2 * y) := by
    rw [hK, axialExchange, blbqExchange]
    congr 1
    simp
  have heq : weights x x (y / 3) y (2 * y) (p.v 4) = bilinear x y (p.v 4) := by
    unfold weights bilinear
    push_cast
    congr 1 <;> ring
  rw [criterion_iff p _ _ (split_unit p hx hv), heq, bilinear_iff]
  norm_cast

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
