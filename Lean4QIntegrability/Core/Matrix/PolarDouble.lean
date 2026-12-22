module

public import Lean4QIntegrability.Core.Matrix.LayerExchange
public import Lean4QIntegrability.Core.Matrix.Sign

/-! # Hermitian dilation of an invertible matrix and its polar factor -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} {D : Matrix ι ι ℂ}

/-- Hermitian dilation, with the original matrix in the upper right block. -/
def double (D : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 0 D Dᴴ 0

theorem double_hermitian (D : Matrix ι ι ℂ) : (double D).IsHermitian := by
  rw [Matrix.IsHermitian, double, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_conjTranspose]

theorem double_toBlocks₁₂ (D : Matrix ι ι ℂ) : (double D).toBlocks₁₂ = D := rfl

private theorem diagonal_nonneg [Finite ι] {A B : Matrix ι ι ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ fromBlocks A 0 0 B := by
  classical
  let := Fintype.ofFinite ι
  have ha' := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hb' := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have h := star_mul_self_nonneg (fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B))
  simpa only [star_eq_conjTranspose, fromBlocks_conjTranspose, ha'.eq, hb'.eq, conjTranspose_zero,
    fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    CFC.sqrt_mul_sqrt_self _ ha, CFC.sqrt_mul_sqrt_self _ hb] using h

variable [Fintype ι]

theorem double_sq (D : Matrix ι ι ℂ) :
    double D * double D = fromBlocks (D * star D) 0 0 (star D * D) := by
  simp only [double, star_eq_conjTranspose, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

open scoped Classical in
/-- The two moduli occupy the diagonal blocks, also for singular matrices. -/
theorem abs_double (D : Matrix ι ι ℂ) :
    CFC.abs (double D) = fromBlocks (CFC.sqrt (D * star D)) 0 0 (CFC.sqrt (star D * D)) := by
  classical
  rw [CFC.abs, (double_hermitian D).isSelfAdjoint.star_eq, double_sq]
  refine CFC.sqrt_unique ?_ (diagonal_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _))
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg D),
    CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg D)]

variable [DecidableEq ι]

theorem double_isUnit (h : IsUnit D) : IsUnit (double D) := by
  have e : double D * fromBlocks 0 (star D)⁻¹ D⁻¹ 0 = 1 := by
    rw [double, ← star_eq_conjTranspose, fromBlocks_multiply,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.star)]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, fromBlocks_one]
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse e)

private theorem diagonal_inv {A B : Matrix ι ι ℂ} (ha : IsUnit A) (hb : IsUnit B) :
    (fromBlocks A 0 0 B)⁻¹ = fromBlocks A⁻¹ 0 0 B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hb), fromBlocks_one]

/-- The off-diagonal blocks of the sign are the polar unitary and its adjoint. -/
theorem matrixSign_double (h : IsUnit D) : matrixSign (double D) = double (polar D) := by
  have hp := (posDef_mul_star h).isStrictlyPositive
  have hq : IsStrictlyPositive (star D * D) := by
    simpa only [star_star] using (posDef_mul_star h.star).isStrictlyPositive
  rw [matrixSign, abs_double, diagonal_inv (IsStrictlyPositive.sqrt _ hp).isUnit
    (IsStrictlyPositive.sqrt _ hq).isUnit, double, double, ← star_eq_conjTranspose,
    ← star_eq_conjTranspose, ← polar_star h]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    polar, star_star]

end
end Lean4QIntegrability.MatrixPath
