module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Gauge
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases

/-! # Reversal of the spin-one two-site identity -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Gauge

open Lean4QIntegrability.ReshetikhinCondition

noncomputable section

def pairReverse : Pair ≃ Pair where
  toFun s := ![s 1, s 0]
  invFun s := ![s 1, s 0]
  left_inv _ := by funext i; fin_cases i <;> rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

private def tripleReverse : (Fin 3 → Fin 3) ≃ (Fin 3 → Fin 3) where
  toFun s := ![s 2, s 1, s 0]
  invFun s := ![s 2, s 1, s 0]
  left_inv _ := by funext i; fin_cases i <;> rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

def reverseBond : Two ≃ₐ[ℂ] Two := Matrix.reindexAlgEquiv ℂ ℂ pairReverse
private def reverseTriple : Three ≃ₐ[ℂ] Three := Matrix.reindexAlgEquiv ℂ ℂ tripleReverse

theorem reverseBond_apply (A : Two) (s t : Pair) :
    reverseBond A s t = A ![s 1, s 0] ![t 1, t 0] := rfl

private theorem reverseTriple_apply (A : Three) (s t : Fin 3 → Fin 3) :
    reverseTriple A s t = A ![s 2, s 1, s 0] ![t 2, t 1, t 0] := rfl

theorem reverse_grad (X : Site) : reverseBond (grad X) = -grad X := by
  ext s t
  rw [reverseBond_apply]
  simp [grad, Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_comm]

private theorem reverse_left (A : Two) :
    reverseTriple (leftBond A) = rightBond (reverseBond A) := by
  ext s t
  rw [reverseTriple_apply, leftBond_apply, rightBond_apply]
  rfl

private theorem reverse_right (A : Two) :
    reverseTriple (rightBond A) = leftBond (reverseBond A) := by
  ext s t
  rw [reverseTriple_apply, rightBond_apply, leftBond_apply]
  rfl

theorem reversed {h K : Two} (id : LocalIdentity h K) :
    LocalIdentity (reverseBond h) (reverseBond K) := by
  have e := congrArg reverseTriple id
  have map (A B : Three) : reverseTriple ⁅A, B⁆ = ⁅reverseTriple A, reverseTriple B⁆ := by
    simp only [Ring.lie_def, map_sub, map_mul]
  have skew (A B : Three) : ⁅A, B⁆ = -⁅B, A⁆ := by simp [Ring.lie_def]
  have neg (A B : Three) : ⁅A, -B⁆ = -⁅A, B⁆ := by simp [Ring.lie_def]; abel
  rw [map, map, map_add, map_sub, reverse_left, reverse_left, reverse_right, reverse_right,
    add_comm, ← neg_sub, skew (rightBond _), neg] at e
  exact neg_injective e

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Gauge
