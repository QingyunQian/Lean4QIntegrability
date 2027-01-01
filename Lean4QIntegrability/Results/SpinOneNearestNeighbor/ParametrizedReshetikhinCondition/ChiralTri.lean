module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralSplit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Adding the currents across a three-site window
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

variable {n : ℕ} {X Y Z M R U V W L T : Endo n}

theorem tri (mr : Commute M R) (mz : Commute M Z) (xr : Commute X R)
    (xy : Commute X Y) (xz : Commute X Z) (yz : Commute Y Z)
    (ml : Commute M L) (mt : Commute M T) (rl : Commute R L)
    (mw : Commute M W) (xt : Commute X T) (ru : Commute R U) (zl : Commute Z L)
    (xu : Commute X U) (xv : Commute X V) (xw : Commute X W)
    (yu : Commute Y U) (yv : Commute Y V) (yw : Commute Y W)
    (zu : Commute Z U) (zv : Commute Z V) :
    ⁅mix X Y M + mix Y Z R, ⁅mix X Y M,mix Y Z R⁆⁆ +
      Complex.I • (⁅mix X Y M,mix U V L⁆ + ⁅mix X Y M,mix V W T⁆ +
        ⁅mix Y Z R,mix U V L⁆) = wingL X Y M L U V + wingR Y Z R T V := by
  have l : ⁅mix Y Z R,mix U V L⁆ = -⁅mix U V L,mix Y Z R⁆ := neg_comm _ _
  rw [cross mr mz xr xy xz (Commute.refl _) yz,
    outer mr mz xr xy yz.symm, inner ml xu xv yu yv,
    cross mt mw xt xv xw yv yw, l, cross rl.symm zl.symm ru.symm yu.symm zu.symm yv.symm zv.symm]
  simp only [wingL, wingR]
  module

theorem map_mix {s t : ℕ} (e : Fin s ↪ Fin t) (X Y M : Endo s) :
    Op.embed e (mix X Y M) = mix (Op.embed e X) (Op.embed e Y) (Op.embed e M) := by
  rw [mix, mix, Op.embed_add, Op.embed_smul, Op.embed_add]

theorem map_L {s t : ℕ} (e : Fin s ↪ Fin t) (X Y M L U V : Endo s) :
    Op.embed e (wingL X Y M L U V) =
      wingL (Op.embed e X) (Op.embed e Y) (Op.embed e M)
        (Op.embed e L) (Op.embed e U) (Op.embed e V) := by
  simp only [wingL, Ring.lie_def, Op.embed_add, Op.embed_smul, Op.embed_mul, Op.embed_sub]

theorem map_R {s t : ℕ} (e : Fin s ↪ Fin t) (X Y M L U : Endo s) :
    Op.embed e (wingR X Y M L U) =
      wingR (Op.embed e X) (Op.embed e Y) (Op.embed e M)
        (Op.embed e L) (Op.embed e U) := by
  simp only [wingR, Ring.lie_def, Op.embed_add, Op.embed_smul, Op.embed_mul, Op.embed_sub]

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
