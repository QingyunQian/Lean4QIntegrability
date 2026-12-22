module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Balancing one-sided operator norm estimates

Cyclically permuting two factors does not change the quasispectrum.
The resulting estimate needs no invertibility of the two weights. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- A bound for distinct self-adjoint left and right weights. -/
theorem norm_sq_sandwich_le {A : Type*} [CStarAlgebra A] {Q R : A}
    (hq : IsSelfAdjoint Q) (hr : IsSelfAdjoint R) (E : A) :
    ‖Q * E * R‖ ^ 2 ≤ ‖Q ^ 2 * E‖ * ‖E * R ^ 2‖ := by
  have cyclic (U V : A) : spectralRadius ℂ (U * V) = spectralRadius ℂ (V * U) := by
    unfold spectralRadius
    rw [quasispectrum.mul_comm]
  have radius (X : A) : (spectralRadius ℂ X).toReal ≤ ‖X‖ := by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) X)
  let U := R * (star E * (Q ^ 2 * E))
  have left : star (Q * E * R) * (Q * E * R) = U * R := by
    simp only [U, star_mul, hq.star_eq, hr.star_eq, sq, mul_assoc]
  have right : R * U = star (E * R ^ 2) * (Q ^ 2 * E) := by
    simp only [U, sq, star_mul, hr.star_eq, mul_assoc]
  rw [← CStarAlgebra.toReal_spectralRadius_star_mul_self_eq_norm_sq, left, cyclic, right]
  exact (radius _).trans ((norm_mul_le _ _).trans_eq (by rw [norm_star, mul_comm]))

/-- Balance the left and right relative errors of a positive definite
matrix in the Euclidean operator norm. No symmetry of `E` is assumed. -/
theorem norm_sq_inv_sqrt_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosDef) (E : Matrix ι ι ℂ) :
    ‖(CFC.sqrt H)⁻¹ * E * (CFC.sqrt H)⁻¹‖ ^ 2 ≤ ‖H⁻¹ * E‖ * ‖E * H⁻¹‖ := by
  have herm : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have self : IsSelfAdjoint (CFC.sqrt H)⁻¹ := herm.inv
  have eq : (CFC.sqrt H)⁻¹ ^ 2 = H⁻¹ := by
    rw [sq, ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ hH.isStrictlyPositive.nonneg]
  simpa only [eq] using norm_sq_sandwich_le self self E

end
end Lean4QIntegrability.MatrixPath
