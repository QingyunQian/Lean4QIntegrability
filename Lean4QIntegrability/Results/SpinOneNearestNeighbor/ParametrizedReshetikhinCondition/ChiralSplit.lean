module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralArrow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Splitting the three-site equation into a left and a right contribution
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

def mix {n : ℕ} (X Y M : Endo n) := M + (1/2 : ℂ) • (X+Y)

def wingL {n : ℕ} (X Y M L U V : Endo n) :=
  (1/2 : ℂ) • ⁅M + (1/2 : ℂ) • X + Y, ⁅M,Y⁆⁆ +
  (Complex.I/2) • (⁅M,U+V⁆ - ⁅L,X+Y⁆ + ⁅M,V⁆ - ⁅L,Y⁆)

def wingR {n : ℕ} (X Y M L U : Endo n) :=
  (-1/2 : ℂ) • ⁅M + X + (1/2 : ℂ) • Y, ⁅M,X⁆⁆ +
  (Complex.I/2) • (⁅M,U⁆ - ⁅L,X⁆)

theorem wings (X Y M L U V : Bond) (e : Commute X Y) :
    wingL X Y M L U V + wingR X Y M L U = (1/2 : ℂ) • residual X Y M L U V := by
  have cross : ⁅X,⁅M,Y⁆⁆ = ⁅Y,⁅M,X⁆⁆ := by
    rw [neg_comm Y M, neg_comm X M, lie_neg, lie_neg, leibniz_lie X Y,
      e.lie_eq, zero_lie, zero_add]
  simp only [wingL, wingR, residual, add_lie, lie_add, lie_sub, smul_lie, cross]
  rw [neg_comm Y M, neg_comm X M]
  simp only [lie_neg]
  module

variable {n : ℕ} {X Y Z U V M R : Endo n}

theorem cross (mr : Commute M R) (mv : Commute M V) (xr : Commute X R)
    (xu : Commute X U) (xv : Commute X V) (yu : Commute Y U) (yv : Commute Y V) :
    ⁅mix X Y M,mix U V R⁆ = (1/2 : ℂ) • (⁅M,U⁆ - ⁅R,Y⁆) := by
  simp only [mix, add_lie, lie_add, smul_lie, lie_smul,
    mr.lie_eq, mv.lie_eq, xr.lie_eq, xu.lie_eq, xv.lie_eq, yu.lie_eq, yv.lie_eq]
  rw [neg_comm R Y]
  module

theorem inner (mr : Commute M R) (xu : Commute X U) (xv : Commute X V)
    (yu : Commute Y U) (yv : Commute Y V) :
    ⁅mix X Y M,mix U V R⁆ = (1/2 : ℂ) • (⁅M,U+V⁆ - ⁅R,X+Y⁆) := by
  simp only [mix, add_lie, lie_add, smul_lie, lie_smul, mr.lie_eq, xu.lie_eq, xv.lie_eq,
    yu.lie_eq, yv.lie_eq]
  rw [neg_comm R X, neg_comm R Y]
  module

theorem outer (mr : Commute M R) (mz : Commute M Z) (xr : Commute X R)
    (xy : Commute X Y) (zy : Commute Z Y) :
    ⁅mix X Y M+mix Y Z R,(1/2 : ℂ) • (⁅M,Y⁆ - ⁅R,Y⁆)⁆ =
    (1/2 : ℂ) • ⁅M + (1/2 : ℂ) • X + Y, ⁅M,Y⁆⁆ +
    (-1/2 : ℂ) • ⁅R + Y + (1/2 : ℂ) • Z, ⁅R,Y⁆⁆ := by
  have a : ⁅X,⁅R,Y⁆⁆ = 0 := by
    rw [leibniz_lie X R, xr.lie_eq, xy.lie_eq, zero_lie, lie_zero, add_zero]
  have b : ⁅Z,⁅M,Y⁆⁆ = 0 := by
    rw [leibniz_lie Z M, mz.symm.lie_eq, zy.lie_eq, zero_lie, lie_zero, add_zero]
  have c : ⁅M,⁅R,Y⁆⁆ = ⁅R,⁅M,Y⁆⁆ := by
    rw [leibniz_lie M R, mr.lie_eq, zero_lie, zero_add]
  simp only [mix, add_lie, smul_lie, lie_smul, lie_sub, a, b, c]
  module

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
