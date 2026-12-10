module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial

open XYZZeroField
open Lean4QIntegrability.SpinHalfNearestNeighbor
open ReshetikhinCondition (leftBond rightBond)

/-- For an invertible oriented coupling, at least one column has nonzero cross
product with the first row. Its corresponding three-letter coefficient survives. -/
public theorem triple_of_det {A : Matrix (Fin 3) (Fin 3) ℂ} (det : A.det ≠ 0) :
    ∃ e d, triple A A 0 e d ≠ 0 := by
  by_contra! none
  let C : Matrix (Fin 3) (Fin 3) ℂ :=
    !![0, -A 0 2, A 0 1; A 0 2, 0, -A 0 0; -A 0 1, A 0 0, 0]
  have zero : C * A = 0 := by
    ext e d
    have h := none e d
    fin_cases e <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three, triple, cross] at * <;>
      linear_combination h
  have cz : C = 0 := calc
    C = C * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det), Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, zero, zero_mul]
  have row : ∀ j, A 0 j = 0 := by
    have x := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 1) cz
    have y := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 2) cz
    have z := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 0) cz
    intro j
    fin_cases j <;> simpa [C] using (by first | exact x | exact y | exact z)
  exact det (Matrix.det_eq_zero_of_row_eq_zero 0 row)

/-- The factor i turns the commutator of the two Hermitian exchange bonds into a
Hermitian three-site density for arbitrary real oriented couplings. -/
public theorem chargeDensity_isHermitian (p : Parameters) :
    (chargeDensity (couplings p)).IsHermitian := by
  have herm := (bondDensity_isHermitian p).eq
  rw [bondDensity_eq] at herm
  simp only [Matrix.IsHermitian, chargeDensity, Ring.lie_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, leftBond, rightBond, Op.embed_conjTranspose,
    herm, Complex.star_def, Complex.conj_I, neg_smul]
  rw [← smul_neg, neg_sub]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial
