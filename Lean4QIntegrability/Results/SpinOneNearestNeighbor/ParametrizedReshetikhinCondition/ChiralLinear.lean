module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralAngles
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralLocal
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralCurrent
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralFlow
public import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A linear parametrization of the local density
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

def realDensity (z w u v : ℝ) :=
  m ((u:ℂ)+Complex.I*v) ((u:ℂ)-Complex.I*v) (weight z w)

theorem shift_linear (u v : ℝ) :
    K ((u:ℂ)+Complex.I*v) ((u:ℂ)-Complex.I*v) =
      u • K 1 1 + v • K Complex.I (-Complex.I) := by
  ext s t
  simp only [K, cycle, act, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.real_smul]
  ring

theorem onsite_linear (z w : ℝ) (i : Fin 2) :
    V (weight z w) i = z • V (weight 1 0) i + w • V (weight 0 1) i := by
  rw [pot, pot, pot]
  ext s t
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  split
  · generalize s i = j
    fin_cases j <;> norm_num [weight] <;> ring
  · simp

def unitZ : Bond := (1/2 : ℂ) • h (weight 1 0)
def unitW : Bond := (1/2 : ℂ) • h (weight 0 1)

theorem real_formula (z w u v : ℝ) :
    realDensity z w u v =
      u • K 1 1 + v • K Complex.I (-Complex.I) + (z • unitZ + w • unitW) := by
  rw [realDensity, m, mix, shift_linear, onsite_linear, onsite_linear z w 1, unitZ, unitW, h, h]
  simp only [smul_add, smul_comm (1/2 : ℂ) z, smul_comm (1/2 : ℂ) w]
  abel

theorem smooth_density {z w u v : ℝ → ℝ} {s : Set ℝ}
    (hz : ContDiffOn ℝ ∞ z s) (hw : ContDiffOn ℝ ∞ w s)
    (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun x => realDensity (z x) (w x) (u x) (v x)) s := by
  simp only [real_formula]
  exact ((hu.smul contDiffOn_const).add (hv.smul contDiffOn_const)).add
    ((hz.smul contDiffOn_const).add (hw.smul contDiffOn_const))

theorem deriv_density {z w u v : ℝ → ℝ} {z' w' u' v' x : ℝ}
    (hz : HasDerivAt z z' x) (hw : HasDerivAt w w' x)
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t => realDensity (z t) (w t) (u t) (v t))
      (realDensity z' w' u' v') x := by
  simp only [real_formula]
  exact ((hu.smul_const _).add (hv.smul_const _)).add ((hz.smul_const _).add (hw.smul_const _))

theorem density_hermitian (z w u v : ℝ) : (realDensity z w u v).IsHermitian := by
  have e : star ((u:ℂ)+Complex.I*v) = (u:ℂ)-Complex.I*v := by simp [sub_eq_add_neg]
  apply Matrix.IsHermitian.add (hermK e)
  have r := (hermV (field_star z w) 0).add (hermV (field_star z w) 1)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, r.eq]
  norm_num

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
