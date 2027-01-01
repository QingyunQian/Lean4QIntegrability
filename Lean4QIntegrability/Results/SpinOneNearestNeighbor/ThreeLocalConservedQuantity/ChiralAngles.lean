module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralPhysical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The common correction parameter from the two real angles
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

def scale (t : ℝ) := 2 * t / Real.sqrt 3

theorem scale_ne {t : ℝ} (ht : t ≠ 0) : scale t ≠ 0 := by
  unfold scale
  exact div_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)

theorem cos_third (u : ℝ) :
    Real.cos u = 4 * (Real.cos (u / 3)) ^ 3 - 3 * Real.cos (u / 3) := by
  rw [← Real.cos_three_mul, show 3 * (u / 3) = u by ring]

theorem roots_of {r z w a : ℝ} (s : z ^ 2 + 3 * w ^ 2 = 3 * r ^ 2)
    (t : w * (w ^ 2 - z ^ 2) = a * r ^ 2) : Roots (weight z w) a ((r : ℂ) ^ 2) := by
  have l : (z : ℂ) ^ 2 + 3 * (w : ℂ) ^ 2 = 3 * (r : ℂ) ^ 2 := by exact_mod_cast s
  have m : (w : ℂ) * ((w : ℂ) ^ 2 - (z : ℂ) ^ 2) = (a : ℂ) * (r : ℂ) ^ 2 := by exact_mod_cast t
  constructor
  · simp [weight]; ring
  · simp [weight]; linear_combination -l
  · simp [weight]; linear_combination 2 * m

theorem trig_roots (t u : ℝ) :
    Roots (weight (-2 * t * Real.sin (u / 3)) (scale t * Real.cos (u / 3)))
      (↑(scale t * Real.cos u)) ((scale t : ℂ) ^ 2) := by
  let r := scale t
  have l : 3 * r ^ 2 = 4 * t ^ 2 := by
    dsimp only [r, scale]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have s : (-2 * t * Real.sin (u / 3)) ^ 2 + 3 * (r * Real.cos (u / 3)) ^ 2 = 3 * r ^ 2 := by
    linear_combination 3 * r ^ 2 * Real.sin_sq_add_cos_sq (u / 3) - (Real.sin (u / 3)) ^ 2 * l
  apply roots_of s
  rw [cos_third u]
  change r * Real.cos (u / 3) * ((r * Real.cos (u / 3)) ^ 2 - (-2 * t * Real.sin (u / 3)) ^ 2)=
    r * (4 * Real.cos (u / 3) ^ 3 - 3 * Real.cos (u / 3)) * r ^ 2
  linear_combination -r * Real.cos (u / 3) * s

def right (r y : ℝ) := forward r (Real.cos (y / 3)) (Real.sin (y / 3))
def left (r y : ℝ) := backward r (Real.cos (y / 3)) (Real.sin (y / 3))

theorem conjugate (r y : ℝ) : star (right r y) = left r y := by
  have gen (w x y : ℝ) : star (forward w x y) = backward w x y := by
    simp [forward, backward, sub_eq_add_neg]
  exact gen _ _ _

theorem norm (r y : ℝ) : right r y * left r y = (r : ℂ) ^ 2 := by
  have e : (Real.sin (y / 3):ℂ) ^ 2 + (Real.cos (y / 3):ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (y / 3)
  unfold right left forward backward
  linear_combination (r : ℂ) ^ 2 * e - (r : ℂ) ^ 2 * (Real.sin (y / 3):ℂ) ^ 2 * Complex.I_sq

theorem condition (r y : ℝ) :
    right r y ^ 3 + left r y ^ 3 + 2 * (↑(-r * Real.cos y):ℂ) * right r y * left r y = 0 := by
  have e : right r y + left r y = 2 * (r : ℂ) * (Real.cos (y / 3):ℂ) := by
    unfold right left forward backward; ring
  have cubic (A B : ℂ) : A ^ 3 + B ^ 3 = (A + B) ^ 3 - 3 * (A * B) * (A + B) := by ring
  rw [cubic, e, norm, mul_assoc (2*_ : ℂ), norm, cos_third y]
  push_cast
  ring

theorem field_star (z w : ℝ) (j : Site) : star (weight z w j) = weight z w j := by
  fin_cases j <;> simp [weight]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
