module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralRate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Differentiating the two diagonal couplings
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

def fieldAt (t u : ℝ) := weight (-2*t*Real.sin (u/3)) (scale t*Real.cos (u/3))
def fieldDot (t u γ : ℝ) := weight (-2*t*γ*Real.cos (u/3)) (-scale t*γ*Real.sin (u/3))

theorem scale_sq (t : ℝ) : 3*scale t^2 = 4*t^2 := by
  rw [scale, div_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem ratio (t : ℝ) : Real.sqrt 3 * scale t = 2*t := by
  rw [scale, mul_div_cancel₀ _ (show Real.sqrt 3 ≠ 0 by positivity)]

theorem balance_at (t u : ℝ) :
    Balance (fieldAt t u) (↑(scale t*Real.cos u)) ((scale t:ℂ)^2) (↑(t*Real.sin u)) := by
  let r := scale t
  let y := -2*t*Real.sin (u/3)
  let w := scale t*Real.cos (u/3)
  have e : y^2+3*w^2=3*r^2 := by
    unfold y w r
    linear_combination 3*scale t^2 * Real.sin_sq_add_cos_sq (u/3) -
      Real.sin (u/3)^2*scale_sq t
  have c : Real.cos u * Real.cos (u/3) + Real.sin u * Real.sin (u/3) =
      2*Real.cos (u/3)^2-1 := by
    rw [← Real.cos_sub, show u-u/3=2*(u/3) by ring, Real.cos_two_mul]
  have s : Real.sin u * Real.cos (u/3) - Real.cos u * Real.sin (u/3) =
      2*Real.sin (u/3)*Real.cos (u/3) := by
    rw [← Real.sin_sub, show u-u/3=2*(u/3) by ring, Real.sin_two_mul]
  have p : (r*Real.cos u)*w - (2/3)*(t*Real.sin u)*y = 2*w^2-r^2 := by
    unfold w y r
    linear_combination scale t^2*c - Real.sin u*Real.sin (u/3)*scale_sq t/3
  have q : (r*Real.cos u)*y + 2*(t*Real.sin u)*w = -2*w*y := by
    unfold w y r
    linear_combination 2*t*scale t*s
  change Balance (weight y w) (↑(r*Real.cos u)) ((r:ℂ)^2) (↑(t*Real.sin u))
  apply balanced
  · exact_mod_cast e
  · have pp := congrArg (fun x : ℝ => (x:ℂ)) p
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_ofNat] using pp
  · exact_mod_cast q

theorem velocity_at (t u γ : ℝ) (i : Site) :
    dx (fieldDot t u γ) i = rt*(γ:ℂ)*z (fieldAt t u) i := by
  apply velocity_field
  · have e : -2*t*γ*Real.cos (u/3) =
        -Real.sqrt 3*γ*(scale t*Real.cos (u/3)) := by
      linear_combination γ*Real.cos (u/3)*ratio t
    unfold rt
    exact_mod_cast e
  · have e : -scale t*γ*Real.sin (u/3) =
        Real.sqrt 3*γ*(-2*t*Real.sin (u/3))/3 := by
      have r := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
      linear_combination γ*Real.sin (u/3)*(scale t*r - Real.sqrt 3 * ratio t)/3
    unfold rt
    exact_mod_cast e

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
