module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainExchange
public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Mathlib.Tactic.FinCases

/-!
# The checked braid as an auxiliary exchange equation
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)

def fuse (A : Bond) : Aux2 :=
  fun s t => A ![s.1,s.2] ![t.1,t.2]

def cut (M : Endo 3) (s t : Site) : Aux2 :=
  fun i j => M ![i.1,i.2,s] ![t,j.1,j.2]

theorem fuse_one : fuse 1 = 1 := by
  ext i j
  simp [fuse, Matrix.one_apply, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]

private def triple : (Site × Site × Site) ≃ Config 3 where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private theorem sum3 (f : Config 3 → ℂ) :
    ∑ i, f i = ∑ x : Site, ∑ y : Site, ∑ z : Site, f ![x,y,z] := by
  rw [← triple.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

theorem cut_left (A : Bond) (M : Endo 3) (s t : Site) :
    cut (leftBond A * M) s t = fuse A * cut M s t := by
  ext i j
  change (leftBond A * M) ![i.1,i.2,s] ![t,j.1,j.2] = _
  rw [Matrix.mul_apply, sum3, Matrix.mul_apply]
  simp only [leftBond_apply, ite_mul, zero_mul]
  simp only [Fintype.sum_prod_type, fuse, cut]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single s]
  · simp
  · intro z _ h
    simp [Ne.symm h]
  · simp

theorem cut_right (A : Bond) (M : Endo 3) (s t : Site) :
    cut (M * rightBond A) s t = cut M s t * fuse A := by
  ext i j
  change (M * rightBond A) ![i.1,i.2,s] ![t,j.1,j.2] = _
  rw [Matrix.mul_apply, sum3, Matrix.mul_apply]
  simp only [rightBond_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single t]
  · simp [Fintype.sum_prod_type, fuse, cut]
  · intro x _ h
    simp [h]
  · simp

theorem cut_middle (A B : Bond) (s t : Site) :
    cut (rightBond A * leftBond B) s t = doubleRow (block A) (block B) s t := by
  ext i j
  change (rightBond A * leftBond B) ![i.1,i.2,s] ![t,j.1,j.2] = _
  rw [Matrix.mul_apply, sum3]
  simp only [rightBond_apply, leftBond_apply, ite_mul, mul_ite, zero_mul, mul_zero]
  simp [doubleRow, block, Matrix.sum_apply, Finset.sum_ite_irrel, mul_comm]

def Braid (E A B : Bond) : Prop :=
  leftBond E * (rightBond A * leftBond B) = rightBond B * leftBond A * rightBond E

theorem from_braid {A B E : Bond} (braid : Braid E A B) (N : ℕ) :
    (fuse E).det • (transfer A N * transfer B N) =
      (fuse E).det • (transfer B N * transfer A N) := by
  refine exchange A B (fuse E) ?_ N
  intro s t
  rw [← cut_middle, ← cut_middle, ← cut_left, ← cut_right, show _ = _ from braid]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
