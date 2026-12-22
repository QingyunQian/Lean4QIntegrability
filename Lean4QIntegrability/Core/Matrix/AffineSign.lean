module

public import Lean4QIntegrability.Core.Matrix.DoubleVector
public import Lean4QIntegrability.Core.Matrix.SignResolvent
public import Lean4QIntegrability.Core.Matrix.WeightedResolvent

/-! # Affine resolvents from the imaginary-axis resolvent of a Hermitian dilation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ℝ}

private theorem positive_signDenom {H : Matrix ι ι ℂ} (h : H.IsHermitian)
    {v : ℝ} (hv : 0 < v) : IsUnit (signDenom H v) := by
  have psd : (H ^ 2).PosSemidef := by
    simpa only [pow_two, h.eq] using posSemidef_conjTranspose_mul_self H
  rw [signDenom, add_comm]
  exact ((Matrix.PosDef.one.smul (sq_pos_of_pos hv)).add_posSemidef
    (psd.smul (sq_nonneg (1 - v)))).isStrictlyPositive.isUnit

/-- The change of variable stays strictly inside the compactified imaginary axis. -/
theorem sign_parameter_mem (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - u) / (Real.sqrt u + Real.sqrt (1 - u)) ∈ Ioo (0 : ℝ) 1 := by
  have a := Real.sqrt_pos.mpr hu.1
  have b := Real.sqrt_pos.mpr (sub_pos.mpr hu.2)
  refine ⟨div_pos b (add_pos a b), (div_lt_one (add_pos a b)).mpr ?_⟩
  exact lt_add_of_pos_left _ a

/-- The upper diagonal block of the squared imaginary-axis resolvent
gives the affine resolvent of `T * star T`. At interior parameters
this works even if `T` is singular. -/
theorem affineResolvent_eq_signR (T : Matrix ι ι ℂ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let d := Real.sqrt u + Real.sqrt (1 - u)
    let R := signR (double T) (Real.sqrt (1 - u) / d)
    affineResolvent (T * star T) u = (d ^ 2)⁻¹ • (star R * R).toBlocks₁₁ := by
  let d := Real.sqrt u + Real.sqrt (1 - u)
  let v := Real.sqrt (1 - u) / d
  let R := signR (double T) v
  have hd : 0 < d := add_pos (Real.sqrt_pos.mpr hu.1)
    (Real.sqrt_pos.mpr (sub_pos.mpr hu.2))
  have hv : 0 < v := (sign_parameter_mem hu).1
  have coeff : (1 - v) ^ 2 = (d ^ 2)⁻¹ * u := by
    have p : 1 - v = Real.sqrt u / d := by
      rw [← div_self hd.ne', show v = Real.sqrt (1 - u) / d from rfl, ← sub_div]
      exact congrArg (· / d) (add_sub_cancel_right _ _)
    rw [p, div_pow, Real.sq_sqrt hu.1.le, div_eq_mul_inv, mul_comm]
  have shift : v ^ 2 = (d ^ 2)⁻¹ * (1 - u) := by
    rw [show v = Real.sqrt (1 - u) / d from rfl, div_pow,
      Real.sq_sqrt (sub_pos.mpr hu.2).le, div_eq_mul_inv, mul_comm]
  have unit := positive_signDenom (double_hermitian T) hv
  have prod : signDenom (double T) v * (star R * R) = 1 := by
    rw [show R = signR (double T) v from rfl, star_mul_signR (double_hermitian T)]
    exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp unit)
  have iden : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) =
      fromBlocks (1 : Matrix ι ι ℂ) 0 0 (1 : Matrix ι ι ℂ) := fromBlocks_one.symm
  rw [← fromBlocks_toBlocks (star R * R)] at prod
  have block := congrArg Matrix.toBlocks₁₁ prod
  simp only [signDenom, pow_two (double T), double_sq, iden, fromBlocks_smul, smul_zero,
    fromBlocks_add, fromBlocks_multiply, toBlocks_fromBlocks₁₁, zero_add, zero_mul, add_zero]
    at block
  rw [coeff, shift, mul_smul, mul_smul, ← smul_add, add_comm, Matrix.smul_mul,
    ← Matrix.mul_smul] at block
  exact Matrix.inv_eq_right_inv block

/-- Apply the affine resolvent by injecting into the first summand, applying
the compactified resolvent and its adjoint, and reading the first component. -/
theorem affineResolvent_apply_eq_signR (T : Matrix ι ι ℂ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (x : EuclideanSpace ℂ ι) :
    let d := Real.sqrt u + Real.sqrt (1 - u)
    let R := signR (double T) (Real.sqrt (1 - u) / d)
    toEuclideanCLM (n := ι) (𝕜 := ℂ) (affineResolvent (T * star T) u) x =
      (((d ^ 2)⁻¹ : ℝ) : ℂ) •
        fstVec (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (star R)
          (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) R (pairVec x 0))) := by
  intro d R
  rw [affineResolvent_eq_signR T hu, ← Complex.coe_smul, map_smul,
    _root_.smul_apply]
  have readout := fstVec_apply (star R * R) (pairVec x 0)
  simp only [fstVec_pairVec, sndVec_pairVec, map_zero, add_zero, map_mul,
    _root_.mul_apply_eq_comp] at readout
  rw [readout]

end
end Lean4QIntegrability.MatrixPath
