module

public import Lean4QIntegrability.Core.Matrix.Cancellation
public import Lean4QIntegrability.Core.Physical.HilbertSchmidt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Comparison of Hermitian differences with exponential products -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Filter Topology Physical
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

private theorem scalar_bound (x : ℝ) :
    x * x ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) *
      (Real.exp (x / 2) - Real.exp (-(x / 2))) := by
  rcases le_total 0 (x / 2) with h | h
  · have e := Real.self_le_sinh_iff.mpr h
    rw [Real.sinh_eq] at e
    exact mul_self_le_mul_self (by linarith) (by linarith)
  · have e := Real.sinh_le_self_iff.mpr h
    rw [Real.sinh_eq] at e
    simpa only [neg_mul_neg] using
      (mul_self_le_mul_self (by linarith : 0 ≤ -x)
        (by linarith : -x ≤ -(Real.exp (x / 2) - Real.exp (-(x / 2)))))

private theorem hsSquared_mixed (U V : unitaryGroup ι ℂ) (Z : Matrix ι ι ℂ) :
    hsSquared (star U.val * Z * V.val) = hsSquared Z := by
  have hu := mem_unitaryGroup_iff.mp U.property
  have hv := mem_unitaryGroup_iff.mp V.property
  unfold hsSquared normalizedTrace
  change (trace (star (star U.val * Z * V.val) * _) / _).re = _
  rw [star_mul, star_mul, star_star, mul_assoc (star V.val), mul_assoc,
    ← mul_assoc U.val, ← mul_assoc U.val, hu, one_mul, ← mul_assoc,
    ← mul_assoc, trace_mul_cycle, ← mul_assoc, hv, one_mul]
  rfl

private theorem diag_exp (ha : A.IsHermitian) (t : ℝ) :
    exp (t • A) = ha.eigenvectorUnitary.val *
      diagonal (fun i => (Real.exp (t * ha.eigenvalues i) : ℂ)) *
        star ha.eigenvectorUnitary.val := by
  rw [← CFC.real_exp_eq_normedSpace_exp (ha.smul (IsSelfAdjoint.all t)).isSelfAdjoint,
    ← cfc_const_mul_id t A ha.isSelfAdjoint, ← cfc_comp Real.exp _ A ha.isSelfAdjoint,
    ha.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private theorem mixed_entry (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) (i j : ι) :
    (star ha.eigenvectorUnitary.val * (exp (t • A) * exp ((-t) • B)) *
      hb.eigenvectorUnitary.val) i j =
      (Real.exp (t * (ha.eigenvalues i - hb.eigenvalues j)) : ℂ) *
        (star ha.eigenvectorUnitary.val * hb.eigenvectorUnitary.val) i j := by
  have hu := mem_unitaryGroup_iff'.mp ha.eigenvectorUnitary.property
  have hv := mem_unitaryGroup_iff'.mp hb.eigenvectorUnitary.property
  rw [diag_exp ha, diag_exp hb]
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
  rw [diagonal_mul, ← Matrix.mul_assoc, mul_diagonal, mul_sub, sub_eq_add_neg,
    Real.exp_add, Complex.ofReal_mul, neg_mul]
  ring

private theorem mixed_sub (ha : A.IsHermitian) (hb : B.IsHermitian) (i j : ι) :
    (star ha.eigenvectorUnitary.val * (A - B) * hb.eigenvectorUnitary.val) i j =
      ((ha.eigenvalues i - hb.eigenvalues j : ℝ) : ℂ) *
        (star ha.eigenvectorUnitary.val * hb.eigenvectorUnitary.val) i j := by
  have hu := mem_unitaryGroup_iff'.mp ha.eigenvectorUnitary.property
  have hv := mem_unitaryGroup_iff'.mp hb.eigenvectorUnitary.property
  rw [congrArg₂ (· - ·) ha.spectral_theorem hb.spectral_theorem,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
  rw [diagonal_mul, ← Matrix.mul_assoc, mul_diagonal, Complex.ofReal_sub, sub_mul,
    mul_comm ((star ha.eigenvectorUnitary.val * hb.eigenvectorUnitary.val) i j)]
  rfl

private theorem exponential_bound (ha : A.IsHermitian) (hb : B.IsHermitian) :
    hsSquared (A - B) ≤
      hsSquared (exp ((1/2 : ℝ) • A) * exp ((-(1/2) : ℝ) • B) -
        exp ((-(1/2) : ℝ) • A) * exp ((1/2 : ℝ) • B)) := by
  rw [← hsSquared_mixed ha.eigenvectorUnitary hb.eigenvectorUnitary (A - B),
    ← hsSquared_mixed ha.eigenvectorUnitary hb.eigenvectorUnitary (_ * _ - _ * _),
    hsSquared_eq, hsSquared_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have neg := mixed_entry ha hb (-(1/2)) i j
  rw [neg_neg] at neg
  rw [mixed_sub ha hb, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
    mixed_entry ha hb, neg, ← sub_mul, ← Complex.ofReal_sub, map_mul, map_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, neg_mul, one_div, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_right (scalar_bound _) (Complex.normSq_nonneg _)

private theorem trace_square (ha : A.IsHermitian) (hb : B.IsHermitian) :
    trace (star (exp ((1/2 : ℝ) • A) * exp ((1/2 : ℝ) • B)) *
      (exp ((1/2 : ℝ) • A) * exp ((1/2 : ℝ) • B))) = trace (exp A * exp B) := by
  have sq (X : Matrix ι ι ℂ) :
      exp ((1/2 : ℝ) • X) * exp ((1/2 : ℝ) • X) = exp X := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves, one_smul]
  rw [star_mul, (ha.smul (IsSelfAdjoint.all (1/2 : ℝ))).exp.isSelfAdjoint.star_eq,
    (hb.smul (IsSelfAdjoint.all (1/2 : ℝ))).exp.isSelfAdjoint.star_eq,
    mul_assoc, ← mul_assoc (exp ((1/2 : ℝ) • A)), sq A, trace_mul_comm, mul_assoc, sq B]

private theorem trace_cross (ha : A.IsHermitian) (hb : B.IsHermitian) :
    star (exp ((1/2 : ℝ) • A) * exp ((1/2 : ℝ) • B)) *
      (exp ((1/2 : ℝ) • (-A)) * exp ((1/2 : ℝ) • (-B))) = 1 := by
  have inv (X : Matrix ι ι ℂ) :
      exp ((1/2 : ℝ) • X) * exp ((1/2 : ℝ) • (-X)) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl ((1/2 : ℝ) • X)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  rw [star_mul, (ha.smul (IsSelfAdjoint.all (1/2 : ℝ))).exp.isSelfAdjoint.star_eq,
    (hb.smul (IsSelfAdjoint.all (1/2 : ℝ))).exp.isSelfAdjoint.star_eq,
    mul_assoc, ← mul_assoc (exp ((1/2 : ℝ) • A)), inv A, one_mul, inv B]

private theorem hsSquared_mixed_exp (ha : A.IsHermitian) (hb : B.IsHermitian) :
    hsSquared (exp ((1/2 : ℝ) • A) * exp ((-(1/2) : ℝ) • B) -
        exp ((-(1/2) : ℝ) • A) * exp ((1/2 : ℝ) • B)) =
      ((trace (exp A * exp (-B)) + trace (exp B * exp (-A)) -
        2 * trace (1 : Matrix ι ι ℂ)) / (Fintype.card ι : ℂ)).re := by
  have cross := trace_cross ha hb.neg
  have cross' := trace_cross ha.neg hb
  rw [neg_neg] at cross cross'
  unfold hsSquared normalizedTrace
  simp only [neg_smul, ← smul_neg]
  rw [← Matrix.star_eq_conjTranspose]
  rw [star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, cross, cross',
    trace_sub, trace_sub, trace_sub, trace_square ha hb.neg, trace_square ha.neg hb,
    trace_mul_comm (exp (-A))]
  congr 2
  ring

/-- The two-sided exponential trace controls the squared distance. The
estimate compares entries between the two different eigenbases. -/
theorem hsSquared_sub_le_exp_trace (ha : A.IsHermitian) (hb : B.IsHermitian) :
    hsSquared (A - B) ≤
      ((trace (exp A * exp (-B)) + trace (exp B * exp (-A)) -
        2 * trace (1 : Matrix ι ι ℂ)) / (Fintype.card ι : ℂ)).re :=
  (exponential_bound ha hb).trans_eq (hsSquared_mixed_exp ha hb)

/-- Squared distance of symmetric exponential increments, written as a trace. -/
theorem hsSquared_exp_sub_neg_exp (ha : A.IsHermitian) :
    hsSquared (exp ((1/2 : ℝ) • A) - exp ((-(1/2) : ℝ) • A)) =
      ((trace (exp A) + trace (exp (-A)) -
        2 * trace (1 : Matrix ι ι ℂ)) / (Fintype.card ι : ℂ)).re := by
  simpa only [smul_zero, neg_zero, exp_zero, mul_one, one_mul] using
    hsSquared_mixed_exp ha (Matrix.isHermitian_zero (n := ι) (α := ℂ))

end
end Lean4QIntegrability.MatrixPath
