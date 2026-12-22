module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Conjugation on Hilbert–Schmidt space

The coordinates of an operator are its columns stacked with `Matrix.vec`.
The identity `Matrix.star_vec_dotProduct_vec` identifies the coordinate
inner product with the Hilbert–Schmidt pairing. Normalizing by the original
dimension does not change the adjoint of the conjugation action.
-/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A D S : Matrix ι ι ℂ}

/-- Conjugation by an invertible matrix. For a singular matrix the nonsingular
inverse convention of `Matrix` gives the zero operator. -/
def hsAd (D : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  D⁻¹ᵀ ⊗ₖ D

/-- Infinitesimal conjugation, acting by the commutator. -/
def hsLie (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ A - Aᵀ ⊗ₖ (1 : Matrix ι ι ℂ)

theorem hsAd_mulVec (D X : Matrix ι ι ℂ) :
    hsAd D *ᵥ X.vec = (D * X * D⁻¹).vec := by
  rw [hsAd, kronecker_mulVec_vec, transpose_transpose]

theorem hsLie_mulVec (A X : Matrix ι ι ℂ) :
    hsLie A *ᵥ X.vec = (⁅A, X⁆).vec := by
  rw [hsLie, sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec,
    transpose_transpose, transpose_one, Matrix.mul_one, Matrix.one_mul, Ring.lie_def, vec_sub]

theorem hsAd_one : hsAd (1 : Matrix ι ι ℂ) = 1 := by
  rw [hsAd, inv_one, transpose_one, one_kronecker_one]

theorem hsAd_mul (A D : Matrix ι ι ℂ) : hsAd (A * D) = hsAd A * hsAd D := by
  rw [hsAd, Matrix.mul_inv_rev, transpose_mul, mul_kronecker_mul]
  rfl

theorem hsAd_conjTranspose (D : Matrix ι ι ℂ) : hsAd Dᴴ = (hsAd D)ᴴ := by
  rw [hsAd, hsAd, conjTranspose_kronecker, ← conjTranspose_nonsing_inv,
    transpose_conjTranspose, conjTranspose_transpose]

theorem hsAd_mul_conjTranspose (D : Matrix ι ι ℂ) :
    hsAd (D * Dᴴ) = hsAd D * (hsAd D)ᴴ := by
  rw [hsAd_mul, hsAd_conjTranspose]

theorem hsAd_isUnit (h : IsUnit D) : IsUnit (hsAd D) :=
  Matrix.IsUnit.kronecker ((Matrix.isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr h)) h

theorem hsAd_inv (h : IsUnit D) : hsAd D⁻¹ = (hsAd D)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← hsAd_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp h), hsAd_one]

theorem hsAd_unitary (h : D ∈ unitaryGroup ι ℂ) : hsAd D ∈ unitaryGroup (ι × ι) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← hsAd_mul_conjTranspose,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp h, hsAd_one]

theorem hsAd_posDef (h : S.PosDef) : (hsAd S).PosDef :=
  h.inv.transpose.kronecker h

section
omit [Fintype ι]

theorem hsLie_conjTranspose (A : Matrix ι ι ℂ) : hsLie Aᴴ = (hsLie A)ᴴ := by
  rw [hsLie, hsLie, conjTranspose_sub, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, transpose_conjTranspose, conjTranspose_transpose]

theorem hsLie_hermitian (h : A.IsHermitian) : (hsLie A).IsHermitian := by
  rw [Matrix.IsHermitian, ← hsLie_conjTranspose, h.eq]

theorem hsLie_smul (z : ℂ) (A : Matrix ι ι ℂ) : hsLie (z • A) = z • hsLie A := by
  rw [hsLie, hsLie, transpose_smul, kronecker_smul, smul_kronecker, smul_sub]

theorem hsLie_real_smul (t : ℝ) (A : Matrix ι ι ℂ) : hsLie (t • A) = t • hsLie A := by
  rw [← Complex.coe_smul, hsLie_smul, Complex.coe_smul]

end

private theorem exp_lift (f : Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × ι) (ι × ι) ℂ)
    (unit : f 1 = 1) (mul : ∀ X Y, f (X * Y) = f X * f Y) (A : Matrix ι ι ℂ) :
    exp (f A) = f (exp A) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (AlgHom.ofLinearMap f unit mul)
    f.continuous_of_finiteDimensional A).symm

theorem exp_one_kronecker (A : Matrix ι ι ℂ) :
    exp ((1 : Matrix ι ι ℂ) ⊗ₖ A) = (1 : Matrix ι ι ℂ) ⊗ₖ exp A := by
  refine exp_lift (kroneckerBilinear (R := ℂ) (1 : Matrix ι ι ℂ)) one_kronecker_one ?_ A
  intro X Y
  change (1 : Matrix ι ι ℂ) ⊗ₖ (X * Y) = (1 : Matrix ι ι ℂ) ⊗ₖ X * ((1 : Matrix ι ι ℂ) ⊗ₖ Y)
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem exp_kronecker_one (A : Matrix ι ι ℂ) :
    exp (A ⊗ₖ (1 : Matrix ι ι ℂ)) = exp A ⊗ₖ (1 : Matrix ι ι ℂ) := by
  refine exp_lift ((kroneckerBilinear (R := ℂ)).flip (1 : Matrix ι ι ℂ))
    (one_kronecker_one (m := ι) (n := ι) (α := ℂ)) ?_ A
  intro X Y
  change (X * Y) ⊗ₖ (1 : Matrix ι ι ℂ) = X ⊗ₖ (1 : Matrix ι ι ℂ) * (Y ⊗ₖ (1 : Matrix ι ι ℂ))
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- Exponentiating the commutator gives conjugation by the exponential. -/
theorem exp_hsLie (A : Matrix ι ι ℂ) : exp (hsLie A) = hsAd (exp A) := by
  have h : Commute ((1 : Matrix ι ι ℂ) ⊗ₖ A) (Aᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [commute_iff_eq, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [hsLie, sub_eq_add_neg, Matrix.exp_add_of_commute _ _ h.neg_right,
    exp_one_kronecker, ← neg_one_smul ℂ, ← smul_kronecker, neg_one_smul,
    exp_kronecker_one, ← transpose_neg, Matrix.exp_transpose, Matrix.exp_neg,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hsAd]

/-- For positive definite `S`, the logarithm of conjugation is commutation
with the Hermitian logarithm of `S`. -/
theorem log_hsAd (h : S.PosDef) : CFC.log (hsAd S) = hsLie (CFC.log S) := by
  have e := exp_hsLie (CFC.log S)
  rw [CFC.exp_log S h.isStrictlyPositive] at e
  have herm : (CFC.log S).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log
  rw [← e, CFC.log_exp _ (hsLie_hermitian herm).isSelfAdjoint]

theorem log_hsAd_mulVec (h : S.PosDef) (X : Matrix ι ι ℂ) :
    CFC.log (hsAd S) *ᵥ X.vec = (⁅CFC.log S, X⁆).vec := by
  rw [log_hsAd h, hsLie_mulVec]

/-- The exponential action, including imaginary-time and unitary conjugation. -/
theorem exp_smul_log_hsAd_mulVec (h : S.PosDef) (z : ℂ) (X : Matrix ι ι ℂ) :
    exp (z • CFC.log (hsAd S)) *ᵥ X.vec =
      (exp (z • CFC.log S) * X * exp (-(z • CFC.log S))).vec := by
  rw [log_hsAd h, ← hsLie_smul, exp_hsLie, hsAd_mulVec, Matrix.exp_neg]

end
end Lean4QIntegrability.MatrixPath
