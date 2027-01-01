module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralCurve
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Parametrized Reshetikhin condition on the full real chiral Potts family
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

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ParametrizedReshetikhinCondition (Satisfies)
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates)
open scoped ContDiff Matrix.Norms.Elementwise

theorem satisfies (p₀ : Parameters) (hp : chiralPotts p₀) :
    Satisfies (periodic.family p₀) := by
  obtain ⟨t,l,u,y,-,-,e,hk,hv⟩ := hp
  obtain ⟨p,pp,ε,pos,h,d⟩ := integral_curve t l u y e
  refine ⟨ε,pos,fun s => density t l (p s),smooth_curve t l h,fun _ _ => density_hermitian _ _ _ _,
    ?_,fun s hs => ?_⟩
  · have eq : density t l (p 0) = splitBond p₀ := by
      rw [pp, density_exp, physical p₀ hk hv, m, mix, add_comm]
      rfl
    change Lean4QIntegrability.ReshetikhinCondition.IsBondDensity (periodic.family p₀) (density t l (p 0))
    rw [eq]
    exact splitBond_generates p₀
  · obtain ⟨q,z₀⟩ := d s hs
    change ∃ W, Lean4QIntegrability.ParametrizedReshetikhinCondition.LocalIdentity
      (density t l (p s)) (deriv (fun x => density t l (p x)) s) W
    have ds : deriv (fun x => density t l (p x)) s = tangent t l (p s) :=
      (derivative q).deriv
    rw [ds]
    have eq : p s = ((p s).1,(p s).2) := rfl
    rw [eq, density_exp, tangent_exp]
    exact criterion t l _ _ z₀

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
