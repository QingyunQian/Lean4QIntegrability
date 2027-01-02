module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralBond
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralLinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# The velocity of the moving Hamiltonian density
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

open scoped ContDiff Matrix.Norms.Elementwise

def density (t l : ℝ) (p : ℝ × ℝ) :=
  realDensity (-2*t*Real.sin (p.1/3)) (scale t*Real.cos (p.1/3))
    (coeff t l*Real.cos (p.2/3)) (coeff t l*Real.sin (p.2/3))

def tangent (t l : ℝ) (p : ℝ × ℝ) :=
  realDensity (-2*t*turn t l p.2*Real.cos (p.1/3)) (-scale t*turn t l p.2*Real.sin (p.1/3))
    (-coeff t l*spin t p.1*Real.sin (p.2/3)) (coeff t l*spin t p.1*Real.cos (p.2/3))

theorem density_exp (t l u y : ℝ) :
    density t l (u,y) = m (right (coeff t l) y) (left (coeff t l) y) (fieldAt t u) := by
  unfold density realDensity right left forward backward fieldAt
  congr 1 <;> push_cast <;> ring

theorem tangent_exp (t l u y : ℝ) :
    tangent t l (u,y) = m (movingK t l u y) (star (movingK t l u y)) (fieldDot t u (turn t l y)) := by
  have z : (↑(-coeff t l*spin t u*Real.sin (y/3)):ℂ) +
      Complex.I*↑(coeff t l*spin t u*Real.cos (y/3)) = movingK t l u y := by
    unfold movingK right forward
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have c (r s : ℝ) : star ((r:ℂ) + Complex.I*s) = (r:ℂ)-Complex.I*s := by simp [sub_eq_add_neg]
  rw [← z, c]
  rfl

theorem smooth_curve {p : ℝ → ℝ × ℝ} {s : Set ℝ} (t l : ℝ)
    (h : ContDiffOn ℝ ∞ p s) : ContDiffOn ℝ ∞ (fun x => density t l (p x)) s := by
  unfold density
  apply smooth_density <;> fun_prop

theorem derivative {p : ℝ → ℝ × ℝ} {x t l : ℝ} (h : HasDerivAt p (flow t l (p x)) x) :
    HasDerivAt (fun r => density t l (p r)) (tangent t l (p x)) x := by
  obtain ⟨a,b⟩ := coords h
  have u := a.div_const 3
  have y := b.div_const 3
  unfold density tangent
  apply deriv_density
  · convert u.sin.const_mul (-2*t) using 1
    unfold turn; ring
  · convert u.cos.const_mul (scale t) using 1
    unfold turn; ring
  · convert y.cos.const_mul (coeff t l) using 1
    unfold spin; ring
  · convert y.sin.const_mul (coeff t l) using 1
    unfold spin; ring

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
