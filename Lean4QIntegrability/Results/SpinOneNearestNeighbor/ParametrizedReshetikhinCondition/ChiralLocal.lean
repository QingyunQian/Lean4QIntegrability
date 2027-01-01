module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralTri
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralPotential
public import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A coboundary for one moving chiral clock density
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

open Lean4QIntegrability.ParametrizedReshetikhinCondition (LocalIdentity)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)
open Super (front_left tail_right)

def m (b c : ℂ) (f : Site → ℂ) := mix (V f 0) (V f 1) (K b c)
def lWing (b c u v : ℂ) (f g : Site → ℂ) :=
  wingL (V f 0) (V f 1) (K b c) (K u v) (V g 0) (V g 1)
def rWing (b c u v : ℂ) (f g : Site → ℂ) :=
  wingR (V f 0) (V f 1) (K b c) (K u v) (V g 0)

theorem left_far (f : Site → ℂ) (X : Bond) :
    Commute (leftBond (V f 0)) (rightBond X) := by
  rw [← front_left, ← tail_right]
  exact skip f 1 X

theorem right_far (f : Site → ℂ) (X : Bond) :
    Commute (leftBond X) (rightBond (V f 1)) := by
  unfold leftBond rightBond V
  rw [embed_site]
  exact (commute_site_embed _ _ _ (by decide)).symm

theorem assembled (b c u v : ℂ) (f g : Site → ℂ) :
    ⁅leftBond (m b c f) + rightBond (m b c f), ⁅leftBond (m b c f),rightBond (m b c f)⁆⁆ +
      Complex.I • (⁅leftBond (m b c f),leftBond (m u v g)⁆ +
        ⁅leftBond (m b c f),rightBond (m u v g)⁆ + ⁅rightBond (m b c f),leftBond (m u v g)⁆) =
      leftBond (lWing b c u v f g) + rightBond (rWing b c u v f g) := by
  have lm (U W X : Bond) : leftBond (mix U W X) =
      mix (leftBond U) (leftBond W) (leftBond X) := map_mix _ _ _ _
  have rm (U W X : Bond) : rightBond (mix U W X) =
      mix (rightBond U) (rightBond W) (rightBond X) := map_mix _ _ _ _
  have ll : leftBond (lWing b c u v f g) = wingL (leftBond (V f 0)) (leftBond (V f 1))
      (leftBond (K b c)) (leftBond (K u v)) (leftBond (V g 0)) (leftBond (V g 1)) := map_L _ _ _ _ _ _ _
  have rr : rightBond (rWing b c u v f g) = wingR (rightBond (V f 0)) (rightBond (V f 1))
      (rightBond (K b c)) (rightBond (K u v)) (rightBond (V g 0)) := map_R _ _ _ _ _ _
  simp only [m,lm,rm,ll,rr,← overlap]
  apply tri
  · exact adjacent b c
  · exact right_far _ _
  · exact left_far _ _
  · exact (adjacentV _ _ _ _).map (emb _)
  · exact left_far _ _
  · rw [overlap]; exact (adjacentV _ _ _ _).map (emb _)
  · exact (cycle_comm _ _ _ _).map (emb _)
  · exact Clock.commute _ _ _ _ _ _
  · exact (Clock.commute _ _ _ _ _ _).symm
  · exact right_far _ _
  · exact left_far _ _
  · exact (left_far _ _).symm
  · exact (right_far _ _).symm
  · exact (adjacentV _ _ _ _).map (emb _)
  · exact (adjacentV _ _ _ _).map (emb _)
  · exact left_far _ _
  · exact (adjacentV _ _ _ _).map (emb _)
  · exact (adjacentV _ _ _ _).map (emb _)
  · exact right_far _ _
  · exact (left_far _ _).symm
  · exact (right_far _ _).symm

theorem local_eq {b c u v d : ℂ} {f g : Site → ℂ} (l : f 0 + f 1 + f 2 = 0)
    (r : ∀ i, Test f g b c u d i) (s : ∀ i, Test f (-g) c b (-v) d i) :
    ∃ W, LocalIdentity (m b c f) (m u v g) W := by
  have h : lWing b c u v f g + rWing b c u v f g =
      (3*b*c) • (V f 1-V f 0) := by
    rw [lWing, rWing, wings _ _ _ _ _ _ (adjacentV _ _ _ _), moving l r s]
    module
  refine ⟨rWing b c u v f g+(3*b*c) • V f 0,?_⟩
  rw [LocalIdentity, assembled, eq_sub_iff_add_eq.mpr h]
  have e : leftBond (V f 1) = rightBond (V f 0) := overlap f
  unfold leftBond rightBond at *
  simp only [Op.embed_add, Op.embed_sub, Op.embed_smul,e]
  module

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
