module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialColumns
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Six axial families satisfying the periodic Reshetikhin condition -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (Satisfies)
open Axial Axial.Weights

noncomputable section

private theorem unit_scale (a b c d e h : ℝ) :
    scaledAxial ⟨axialExchange a b c d e, diagonalField 0 h⟩ 1 a b c d e h := by
  refine ⟨by simp, by simp [diagonalField], ?_⟩
  intro i hi
  fin_cases i <;> first | rfl | contradiction

private theorem satisfies_of_axial (p : Parameters) {t a b c d e h : ℝ}
    (hp : scaledAxial p t a b c d e h) (hz : (weights a b c d e h).Vanish) :
    Satisfies (periodic.family p) := by
  refine ⟨splitBond p, splitBond_generates p, (t : ℂ) ^ 3 • (weights a b c d e h).witness.bond, ?_⟩
  change Lean4QIntegrability.ReshetikhinCondition.LocalIdentity (splitBond p) _
  rw [standard p hp]
  exact lift_identity (identity_of_vanish _ hz) _ _

/-- XXC, including all values of the diagonal parameter. -/
public theorem periodicXXC : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.xxc where
  nonempty := ⟨⟨Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, 0, 0, -1 / 2, -1 / 2], 0⟩, 1, 0, one_ne_zero,
    by norm_num, by funext i; fin_cases i <;> norm_num [diagonalField]⟩
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨l, x, -, hK, hv⟩ := hp
    have h : scaledAxial p l 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9) := by
      have eq : l * (-2 * x / 9) = -2 * l * x / 9 := by ring
      have half : l * (-1 / 2) = -l / 2 := by ring
      refine ⟨by rw [hK, axialExchange, eq, half]; simp, by rw [hv, eq]; rfl, ?_⟩
      intro i hi
      rw [hv]
      fin_cases i <;> first | rfl | contradiction
    apply satisfies_of_axial p h
    norm_num [Vanish, weights, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉]
    ring

public theorem periodicHYC3 : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.hyc3 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨t, s, -, hs, h⟩ := hp
    apply satisfies_of_axial p h
    rcases hs with rfl | rfl <;> norm_num [Vanish, weights, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉]

/-- The polynomial computation here does not require the two exclusions in HYC6. -/
private theorem six (x s : ℝ) (hs : isSign s) :
    (weights ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18) ((s + 2 * x) / 2) 1
      (4 * (1 - x ^ 2) / 9)).Vanish := by
  rcases hs with rfl | rfl <;>
    simp only [Vanish, weights, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉] <;>
    push_cast
  all_goals repeat' apply And.intro
  all_goals ring

public theorem periodicHYC6 : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.hyc6 where
  nonempty := ⟨_, 1, 1, 0, one_ne_zero, Or.inl rfl, by norm_num, by norm_num, unit_scale _ _ _ _ _ _⟩
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨t, s, x, -, hs, -, -, h⟩ := hp
    exact satisfies_of_axial p h (six x s hs)

/-- ZF is the negative of the unrestricted sign-minus HYC6 form, so the proof
also covers the two values excluded from the registered HYC6 domain. -/
public theorem periodicZF : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.zf where
  nonempty := ⟨_, 1, 0, one_ne_zero, unit_scale _ _ _ _ _ _⟩
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨t, x, -, hK, hv, hoff⟩ := hp
    apply satisfies_of_axial (t := -t) p _ (six x (-1) (Or.inr rfl))
    refine ⟨?_, ?_, hoff⟩
    · rw [hK]
      congr 1 <;> ring
    · rw [hv]
      ring

public theorem periodicHYC5 : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.hyc5 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨t, s, -, hs, h⟩ := hp
    apply satisfies_of_axial p h
    have sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have cube : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by rw [pow_succ, sq]
    rcases hs with rfl | rfl <;>
      simp only [Vanish, weights, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉] <;>
      push_cast
    all_goals repeat' apply And.intro
    all_goals ring_nf
    all_goals (simp only [cube, sq]; ring)

/-- After eliminating the reciprocal of the golden ratio, the only algebraic
relation needed for the fourth family is `u^4 = u^2 + 1`. -/
private theorem four (u s : ℂ) (hu : u ^ 4 = u ^ 2 + 1) (hs : s = 1 ∨ s = -1) :
    (Weights.mk (-(u ^ 2) / 4) (1 + 3 * u ^ 2 / 4) (5 * u ^ 2 / 4) 0 (s * u) 1).Vanish := by
  have h₅ : u ^ 5 = u ^ 3 + u := by rw [pow_succ, hu]; ring
  rcases hs with rfl | rfl <;> simp only [Vanish, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉]
  all_goals repeat' apply And.intro
  all_goals ring_nf
  all_goals (simp only [h₅, hu]; ring)

public theorem periodicHYC4 : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.hyc4 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := split_applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨t, s, -, hs, h⟩ := hp
    apply satisfies_of_axial p h
    let φ := (1 + Real.sqrt 5) / 2
    have pos : 0 < φ := by unfold φ; positivity
    have golden : φ ^ 2 = φ + 1 := by
      unfold φ
      linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
    have field : (φ - 3) / (18 * φ) = (4 - 3 * φ) / 18 := by
      rw [div_eq_iff (by positivity)]
      linear_combination 3 * golden
    let u : ℂ := (Real.sqrt φ : ℝ)
    have sq : u ^ 2 = (φ : ℂ) := by
      unfold u
      rw [← Complex.ofReal_pow, Real.sq_sqrt pos.le]
    have quartic : u ^ 4 = u ^ 2 + 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq]
      exact_mod_cast golden
    rw [field]
    have e : weights (-(φ + 1) / 2) (s * Real.sqrt φ / 2) ((1 + 3 * φ) / 18)
        (-s * Real.sqrt φ / 2) 1 ((4 - 3 * φ) / 18) =
        Weights.mk (-(u ^ 2) / 4) (1 + 3 * u ^ 2 / 4) (5 * u ^ 2 / 4) 0 ((s : ℂ) * u) 1 := by
      rw [sq]
      unfold weights u
      push_cast
      congr 1 <;> ring
    rw [e]
    apply four _ _ quartic
    rcases hs with rfl | rfl <;> simp

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
