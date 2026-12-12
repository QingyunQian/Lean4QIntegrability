module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Matrix.Basic

/-! The entrywise coefficient identification between matrices of formal
series and formal series of finite matrices preserves the ordered product. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open PowerSeries Matrix
noncomputable section

variable {K ι : Type*} [Semiring K] [Fintype ι] [DecidableEq ι]

def matrixSeries : Matrix ι ι (PowerSeries K) →+* PowerSeries (Matrix ι ι K) where
  toFun M := mk (fun k => M.map (coeff k))
  map_zero' := by ext k i j; simp
  map_one' := by
    ext k i j
    simp only [coeff_mk, Matrix.map_apply, Matrix.one_apply, coeff_one]
    split_ifs <;> simp_all [Matrix.one_apply]
  map_add' A B := by ext k i j; simp
  map_mul' A B := by
    ext k i j
    simp only [coeff_mk, Matrix.map_apply, Matrix.mul_apply, map_sum, coeff_mul, Matrix.sum_apply]
    exact Finset.sum_comm

@[simp] theorem coeff_matrixSeries (M : Matrix ι ι (PowerSeries K)) (n : ℕ) :
    coeff n (matrixSeries M) = M.map (coeff n) := by
  exact coeff_mk n (fun k => M.map (coeff k))

private theorem first_mul (P Q : PowerSeries K) : coeff 1 (P * Q) =
    coeff 1 P * constantCoeff Q + constantCoeff P * coeff 1 Q := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0,1), (1,0)} from rfl]
  simp [add_comm, coeff_zero_eq_constantCoeff_apply]

/-- First coefficient of a noncommutative ordered product, with a single
first variation at each possible index. -/
theorem first_product {N : ℕ} (f : Fin N → PowerSeries K) :
    coeff 1 (List.ofFn f).prod = ∑ i : Fin N, (List.ofFn fun j =>
      if i = j then coeff 1 (f j) else constantCoeff (f j)).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, first_mul, Fin.sum_univ_succ, ih, Finset.mul_sum,
      map_list_prod, List.map_ofFn]
    congr 1
    · simp [List.ofFn_succ, Function.comp_def, Ne.symm (Fin.succ_ne_zero _)]
    · apply Finset.sum_congr rfl
      intro i _
      simp [List.ofFn_succ]

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
