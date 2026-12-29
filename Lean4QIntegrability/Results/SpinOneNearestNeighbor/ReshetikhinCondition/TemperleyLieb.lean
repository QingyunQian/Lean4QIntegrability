module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Bond
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A singlet on either side of a spectator spin gives a rectangular matrix.
Contracting the two orientations leaves the identity on the spectator. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)

noncomputable section

private theorem singlet_square (w : Fin 3 → ℂ) :
    singlet w * singlet w = (∑ i, w i ^ 2) • singlet w := by
  let e : Fin 3 → Fin 2 → Fin 3 := fun i => ![i, Fin.rev i]
  have inj : Function.Injective e := fun _ _ h => congrFun h 0
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)), Finset.sum_image inj.injOn]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x 1 = Fin.rev (x 0) <;> by_cases hy : y 1 = Fin.rev (y 0) <;>
      simp [singlet, e, hx, hy]
    ring
  · intro u _ miss
    have h : u 1 ≠ Fin.rev (u 0) := by
      intro h
      apply miss
      refine Finset.mem_image.mpr ⟨u 0, Finset.mem_univ _, ?_⟩
      funext j
      fin_cases j
      · rfl
      · exact h.symm
    simp [singlet, h]

private abbrev Insertion := Matrix (Fin 3 → Fin 3) (Fin 3) ℂ

private def insertLeft (w : Fin 3 → ℂ) : Insertion :=
  Matrix.of fun x i => if x 2 = i ∧ x 1 = Fin.rev (x 0) then w (x 0) else 0

private def insertRight (w : Fin 3 → ℂ) : Insertion :=
  Matrix.of fun x i => if x 0 = i ∧ x 2 = Fin.rev (x 1) then w (x 1) else 0

private theorem factor_left (w : Fin 3 → ℂ) :
    leftBond (singlet w) = insertLeft w * (insertLeft w).transpose := by
  ext x y
  rw [leftBond_apply, Matrix.mul_apply, Finset.sum_eq_single_of_mem (x 2) (Finset.mem_univ _)]
  · by_cases h : x 2 = y 2
    · by_cases hx : x 1 = Fin.rev (x 0) <;> by_cases hy : y 1 = Fin.rev (y 0) <;>
        simp [insertLeft, singlet, h, hx, hy]
    · simp [insertLeft, h, Ne.symm h]
  · intro j _ hj
    simp [insertLeft, Ne.symm hj]

private theorem factor_right (w : Fin 3 → ℂ) :
    rightBond (singlet w) = insertRight w * (insertRight w).transpose := by
  ext x y
  rw [rightBond_apply, Matrix.mul_apply, Finset.sum_eq_single_of_mem (x 0) (Finset.mem_univ _)]
  · by_cases h : x 0 = y 0
    · by_cases hx : x 2 = Fin.rev (x 1) <;> by_cases hy : y 2 = Fin.rev (y 1) <;>
        simp [insertRight, singlet, h, hx, hy]
    · simp [insertRight, h, Ne.symm h]
  · intro j _ hj
    simp [insertRight, Ne.symm hj]

private theorem contract (w : Fin 3 → ℂ) (hw : ∀ i, w i * w (Fin.rev i) = 1) :
    (insertLeft w).transpose * insertRight w = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ![j, Fin.rev j, i] (Finset.mem_univ _)]
  · simp [insertLeft, insertRight, Matrix.one_apply, mul_ite, hw]
  · intro u _ hne
    simp only [insertLeft, insertRight, Matrix.of_apply, Matrix.transpose_apply]
    split
    · rename_i hl
      split
      · rename_i hr
        exfalso
        apply hne
        funext k
        fin_cases k
        · exact hr.1
        · exact hl.2.trans (congrArg Fin.rev hr.1)
        · exact hl.1
      · exact mul_zero _
    · exact zero_mul _

private theorem sandwich (L R : Insertion) (h : L.transpose * R = 1)
    (k : R.transpose * L = 1) :
    L * L.transpose * (R * R.transpose) * (L * L.transpose) = L * L.transpose := by
  rw [Matrix.mul_assoc L L.transpose, ← Matrix.mul_assoc L.transpose, h, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc R.transpose, k, Matrix.one_mul]

public theorem singlet_hecke (w : Fin 3 → ℂ) (hw : ∀ i, w i * w (Fin.rev i) = 1) :
    Hecke (singlet w) (∑ i, w i ^ 2) where
  square := singlet_square w
  braid := by
    have h := contract w hw
    have k : (insertRight w).transpose * insertLeft w = 1 := by
      simpa using congrArg Matrix.transpose h
    rw [factor_left, factor_right, sandwich _ _ h k, sandwich _ _ k h]

end
end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
