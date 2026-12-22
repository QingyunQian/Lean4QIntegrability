module

public import Lean4QIntegrability.Core.Matrix.HSAdjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Operator norm estimates on Hilbert–Schmidt space -/

namespace Lean4QIntegrability.MatrixPath

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unital positive linear map preserves the scalar upper bound for a Gram matrix. -/
private theorem gram_bound (f : Matrix ι ι ℂ →ₗ[ℝ] Matrix (ι × ι) (ι × ι) ℂ)
    (unit : f 1 = 1) (pos : ∀ X, 0 ≤ X → 0 ≤ f X)
    (A B : Matrix ι ι ℂ) (hb : 0 ≤ B) (norm : ‖B‖ = ‖A‖ * ‖A‖)
    (gram : star (f A) * f A = f B) : ‖f A‖ ≤ ‖A‖ := by
  have le : B ≤ ‖B‖ • (1 : Matrix ι ι ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap B (norm_nonneg _) hb).mp le_rfl
  have h := pos _ (sub_nonneg.mpr le)
  rw [map_sub, map_smul, unit, sub_nonneg, ← gram,
    ← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg B) (star_mul_self_nonneg _),
    CStarRing.norm_star_mul_self, norm, ← sq, ← sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem one_kronecker_norm_le (A : Matrix ι ι ℂ) :
    ‖(1 : Matrix ι ι ℂ) ⊗ₖ A‖ ≤ ‖A‖ := by
  let f : Matrix ι ι ℂ →ₗ[ℝ] Matrix (ι × ι) (ι × ι) ℂ :=
    kroneckerBilinear (R := ℝ) (1 : Matrix ι ι ℂ)
  refine gram_bound f one_kronecker_one ?_ A (star A * A) (star_mul_self_nonneg _)
    CStarRing.norm_star_mul_self ?_
  · exact fun X h => nonneg_iff_posSemidef.mpr
      (PosSemidef.one.kronecker (nonneg_iff_posSemidef.mp h))
  · change star ((1 : Matrix ι ι ℂ) ⊗ₖ A) * ((1 : Matrix ι ι ℂ) ⊗ₖ A) =
      (1 : Matrix ι ι ℂ) ⊗ₖ (star A * A)
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, star_eq_conjTranspose]

theorem transpose_kronecker_one_norm_le (A : Matrix ι ι ℂ) :
    ‖Aᵀ ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ ‖A‖ := by
  let f : Matrix ι ι ℂ →ₗ[ℝ] Matrix (ι × ι) (ι × ι) ℂ :=
    ((kroneckerBilinear (R := ℝ)).flip (1 : Matrix ι ι ℂ)).comp
      (transposeLinearEquiv ι ι ℝ ℂ).toLinearMap
  refine gram_bound f ?_ ?_ A (A * star A) (mul_star_self_nonneg _)
    CStarRing.norm_self_mul_star ?_
  · change (1 : Matrix ι ι ℂ)ᵀ ⊗ₖ (1 : Matrix ι ι ℂ) = 1
    rw [transpose_one, one_kronecker_one]
  · exact fun X h => nonneg_iff_posSemidef.mpr
      ((nonneg_iff_posSemidef.mp h).transpose.kronecker PosSemidef.one)
  · change star (Aᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) * (Aᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) =
      (A * star A)ᵀ ⊗ₖ (1 : Matrix ι ι ℂ)
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, transpose_mul, star_eq_conjTranspose,
      transpose_conjTranspose, conjTranspose_transpose]

public theorem hsAd_norm_le (D : Matrix ι ι ℂ) : ‖hsAd D‖ ≤ ‖D⁻¹‖ * ‖D‖ := by
  have e : hsAd D = (D⁻¹ᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ D) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hsAd]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul (transpose_kronecker_one_norm_le D⁻¹)
    (one_kronecker_norm_le D) (norm_nonneg _) (norm_nonneg _))

public theorem hsLie_norm_le (A : Matrix ι ι ℂ) : ‖hsLie A‖ ≤ 2 * ‖A‖ := by
  rw [hsLie, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (one_kronecker_norm_le A)
    (transpose_kronecker_one_norm_le A))

end Lean4QIntegrability.MatrixPath
