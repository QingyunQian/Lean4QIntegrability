module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Averaging
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.AxialFrames
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Four product-state entries exclude a top-order correction

All four transitions change both endpoints. Two have the same
contribution from the unknown correction and opposite cubic terms.
The three remaining correction entries cancel in a weighted cycle.
No assumptions on the correction matrix are used.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial (Weights ket ket_apply)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

theorem forget_shift (w : Weights) (s : ℂ) (D : Bond) :
    cubic (axial w s) + growth (axial w s) D D =
    cubic w.bond + growth w.bond D D := by
  have l : leftBond (axial w s) = leftBond w.bond + s • (1 : Triple) := by
    simp only [axial, leftBond, Op.embed_add, Op.embed_smul, Op.embed_one]
  have r : rightBond (axial w s) = rightBond w.bond + s • (1 : Triple) := by
    simp only [axial, rightBond, Op.embed_add, Op.embed_smul, Op.embed_one]
  have z (X : Triple) : ⁅(1 : Triple),X⁆ = 0 := by simp [Ring.lie_def]
  have y (X : Triple) : ⁅X,(1 : Triple)⁆ = 0 := by simp [Ring.lie_def]
  simp only [cubic, growth, l, r, add_lie, lie_add, smul_lie, lie_smul, z, y, smul_zero,
    add_zero]

theorem outer_entry (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D))
    (i j k l m n : Fin 3) (a : i ≠ l) (b : k ≠ n) :
    w.expansion l m n ![i,j,k] + (⁅block w.bond i l, block (mirror D) k n⁆ j m -
      ⁅block D i l, block (mirror w.bond) k n⁆ j m) = 0 := by
  obtain ⟨U,V,eq⟩ := low
  have e := congrFun (congrFun eq ![i,j,k]) ![l,m,n]
  rw [Matrix.add_apply, growth, Matrix.sub_apply, middle, middle] at e
  rw [← Weights.columns, ket, Matrix.mulVec_single_one, Matrix.col_apply,
    Weights.residual, Matrix.sub_apply, Matrix.sub_apply]
  unfold cubic at e
  rw [sub_add_eq_add_sub, e, Matrix.add_apply]
  simp [leftBond_apply, rightBond_apply, a, b]

theorem top_equations (w : Weights) (D : Bond)
    (low : Short (cubic w.bond + growth w.bond D D)) :
    w.p₂ = 0 ∧ w.e * w.p₁ + w.q * w.p₆ = 0 := by
  have f := outer_entry w D low
  have u := f 0 0 2 1 0 1 (by decide) (by decide)
  have v := f 0 0 2 1 1 0 (by decide) (by decide)
  have z := f 0 2 2 2 1 1 (by decide) (by decide)
  have t := f 0 1 2 1 2 0 (by decide) (by decide)
  simp [Weights.expansion, ket_apply, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three,
    block, mirror, Weights.bond, Weights.act] at u v z t
  constructor
  · linear_combination (z - v) / 2
  · linear_combination -w.e * u - w.r * (v + z) / 2 - w.q * t

theorem obstructed (w : Weights) (s : ℂ)
    (fail : ¬ (w.p₂ = 0 ∧ w.e * w.p₁ + w.q * w.p₆ = 0)) :
    Obstructed (axial w s) := by
  intro D low
  rw [forget_shift] at low
  exact fail (top_equations w D low)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
