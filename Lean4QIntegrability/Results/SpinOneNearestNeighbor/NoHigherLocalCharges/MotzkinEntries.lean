module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinVertex
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Averaging
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# A two-entry obstruction

The transitions 110 → 002 and 211 → 022 change both endpoints. Their
difference cancels the only possible correction entry for arbitrary D.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial (State ket ket_apply)
open scoped Matrix

namespace Vertex

def value (w : Vertex) (D : Bond) (i j k l m n : Fin 3) : ℂ :=
  ((cubic w.bond) *ᵥ ket l m n) ![i,j,k] +
    (⁅block w.bond i l, block (mirror D) k n⁆ j m -
      ⁅block D i l, block (mirror w.bond) k n⁆ j m)

def delta (w : Vertex) (D : Bond) (i j k l m n : Fin 3) : ℂ :=
  w.value D i j k l m n -
    (if i = l then w.value D 2 j k 2 m n else 0) -
    (if k = n then w.value D i j 2 l m 2 else 0) +
    (if i = l ∧ k = n then w.value D 2 j 2 2 m 2 else 0)

theorem difference (w : Vertex) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) (i j k l m n : Fin 3) :
    w.delta D i j k l m n = 0 := by
  obtain ⟨U,V,eq⟩ := low
  have ev (i j k l m n : Fin 3) :
      w.value D i j k l m n =
        (if k = n then U ![i,j] ![l,m] else 0) + (if i = l then V ![j,k] ![m,n] else 0) := by
    have e := congrFun (congrFun eq ![i,j,k]) ![l,m,n]
    rw [Matrix.add_apply, growth, Matrix.sub_apply, middle, middle] at e
    rw [value, ket, Matrix.mulVec_single_one, Matrix.col_apply, e, Matrix.add_apply]
    simp [leftBond_apply, rightBond_apply]
    rfl
  by_cases a : i = l <;> by_cases b : k = n <;>
    simp [delta, ev, a, b]
  ring

theorem obstruction (w : Vertex) (hr : w.r ≠ 0) (hq : w.q ≠ 0)
    (D : Bond) (low : Short (cubic w.bond + growth w.bond D D)) : False := by
  apply mul_ne_zero hq (pow_ne_zero 2 hr)
  have u := w.difference D low 0 0 2 1 1 0
  have v := w.difference D low 0 2 2 2 1 1
  simp [Vertex.delta] at u v
  simp only [Vertex.value, cubic, Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Vertex.left_act, Vertex.right_act, Vertex.act] at u v
  simp [ket_apply, Matrix.mul_apply, Fin.sum_univ_three, block, mirror, Vertex.bond,
    Vertex.act] at u v
  linear_combination (u - v) / 4

end Vertex

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin
