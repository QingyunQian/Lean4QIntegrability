module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralBalance
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# The derivative of the cyclic shift amplitude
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

namespace Parametric

theorem rotate {r u v C S : ℝ}
    (hc : u * C + v * S = u ^ 2 - v ^ 2) (hs : u * S - v * C = 2 * u * v) :
    backward r u v ^ 2 = forward r u v * ((r : ℂ) * ((C : ℂ) - Complex.I * S)) := by
  have a : (u : ℂ) * C + (v : ℂ) * S = (u : ℂ) ^ 2 - (v : ℂ) ^ 2 := by exact_mod_cast hc
  have b : (u : ℂ) * S - (v : ℂ) * C = 2 * (u : ℂ) * v := by exact_mod_cast hs
  unfold backward forward
  linear_combination -(r : ℂ) ^ 2 * a + (r : ℂ) ^ 2 * Complex.I * b +
    (r : ℂ) ^ 2 * ((v : ℂ) ^ 2 + (v : ℂ) * S) * Complex.I_sq

theorem square_left (r y : ℝ) :
    left r y ^ 2 = right r y * ((r : ℂ) * (↑(Real.cos y) - Complex.I * Real.sin y)) := by
  apply rotate
  · rw [mul_comm _ (Real.cos y), mul_comm _ (Real.sin y), ← Real.cos_sub,
      show y - y / 3 = 2 * (y / 3) by ring, Real.cos_two_mul]
    linear_combination Real.sin_sq_add_cos_sq (y / 3)
  · rw [mul_comm _ (Real.sin y), mul_comm _ (Real.cos y), ← Real.sin_sub,
      show y - y / 3 = 2 * (y / 3) by ring, Real.sin_two_mul]
    ring

def coeff (t l : ℝ) := -(2 * t * l / Real.sqrt 3)
def turn (t l y : ℝ) := t * l * Real.sin y
def spin (t u : ℝ) := t * Real.sin u

theorem squared (t l u y : ℝ) (e : Real.cos u = l * Real.cos y) :
    left (coeff t l) y ^ 2 = right (coeff t l) y *
      (-(↑(scale t * Real.cos u) : ℂ) + (2 / 3) * Complex.I * rt * ↑(turn t l y)) := by
  have a : coeff t l * Real.cos y = -(scale t * Real.cos u) := by
    unfold coeff scale
    rw [e]
    ring
  have b : -coeff t l * Real.sin y = (2 / 3) * Real.sqrt 3 * turn t l y := by
    have w : scale t = 2 / 3 * Real.sqrt 3 * t := by
      linear_combination (Real.sqrt 3 * ratio t - scale t * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)) / 3
    rw [show coeff t l = -scale t * l by unfold coeff scale; ring, w, turn]
    ring
  have ac : (coeff t l : ℂ) * Real.cos y = -(↑(scale t * Real.cos u) : ℂ) := by exact_mod_cast a
  have bc : -(coeff t l : ℂ) * Real.sin y = (2 / 3) * rt * ↑(turn t l y) := by
    have bb := congrArg (fun w : ℝ => (w : ℂ)) b
    simpa only [rt, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat] using bb
  rw [square_left]
  congr 1
  linear_combination ac + Complex.I * bc

def movingK (t l u y : ℝ) := Complex.I * (spin t u : ℂ) * right (coeff t l) y

theorem criterion (t l u y : ℝ) (e : Real.cos u = l * Real.cos y) :
    ∃ W, Lean4QIntegrability.ParametrizedReshetikhinCondition.LocalIdentity
      (m (right (coeff t l) y) (left (coeff t l) y) (fieldAt t u))
      (m (movingK t l u y) (star (movingK t l u y)) (fieldDot t u (turn t l y))) W := by
  have h := test_of (balance_at t u) (velocity_at t u (turn t l y)) (squared t l u y e)
  exact local_eq (trig_roots t u).center h (test_conj h (field_star _ _) (field_star _ _)
    (conjugate _ _) (by simp))

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
