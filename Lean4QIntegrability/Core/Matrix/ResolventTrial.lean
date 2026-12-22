module

public import Lean4QIntegrability.Core.Matrix.PolarBand
public import Lean4QIntegrability.Core.Matrix.BandCutoff

/-! # Approximating a resolvent by linearly tapered vectors -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
  {n b : ℕ} {P : Fin n → Matrix ι ι ℂ} {K u : ℝ}

local notation (name := trialAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

theorem signR_right (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    signFactor H u * signR H u = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u))

theorem signR_left (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    signR H u * signFactor H u = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u))

/-- At every nonzero imaginary shift the inverse is uniformly bounded,
without a spectral gap assumption uniform in dimension. -/
theorem norm_signR_le (h : H.IsHermitian) (hu : IsUnit H) (pos : 0 < u) :
    ‖signR H u‖ ≤ 2 / u := by
  have one : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (Matrix ι ι ℂ) with sub | nontriv
    · rw [Subsingleton.elim (1 : Matrix ι ι ℂ) 0, norm_zero]
      norm_num
    exact CStarRing.norm_one.le
  have eq := signR_right h hu u
  rw [signFactor, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    add_comm, ← eq_sub_iff_add_eq] at eq
  have e := norm_sub_le (1 : Matrix ι ι ℂ) ((1 - u) • (H * signR H u))
  rw [← eq, norm_smul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos] at e
  rw [le_div_iff₀ pos, mul_comm]
  exact e.trans ((add_le_add one (signR_contraction h hu u)).trans_eq (by norm_num))

private theorem residual_eq (h : H.IsHermitian) (hu : IsUnit H)
    (u : ℝ) (W : Matrix ι ι ℂ) :
    signFactor H u * W * signR H u - W =
      (H * W * H⁻¹ - W) * ((1 - u) • (H * signR H u)) := by
  have e : signFactor H u * W - W * signFactor H u = (1 - u) • (H * W - W * H) := by
    simp only [signFactor, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, add_sub_add_right_eq_sub, smul_sub]
  have q := congrArg (fun X => X * signR H u) e
  simp only [Matrix.sub_mul, Matrix.mul_assoc W (signFactor H u), signR_right h hu,
    Matrix.mul_one] at q
  rw [q, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_assoc _ H⁻¹, Matrix.nonsing_inv_mul_cancel_left H _ ((isUnit_iff_isUnit_det H).mp hu)]
  simp only [Matrix.mul_assoc]

private theorem applied_le (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖T A x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa only [l2_opNorm_toEuclideanCLM] using (T A).le_opNorm x

/-- A linearly tapered trial vector has a small residual. In particular
the error contains no factor of the norm of the full matrix. -/
theorem norm_signFactor_cutoff_residual (hP : BlockResolution P)
    (h : H.IsHermitian) (s : BandSimilarity P b H K) (u : ℝ)
    {N r : ℕ} (hN : 0 < N) (x : EuclideanSpace ℂ ι)
    (support : ∀ i, r < i.val → T (P i) x = 0) :
    ‖T (signFactor H u) (T (bandCutoff P N) (T (signR H u) x)) - x‖ ≤
      ((2 * (b : ℝ) + 1) ^ 2 * K * b / N + (r : ℝ) / N) * ‖x‖ := by
  let W := bandCutoff P N
  have a : ‖signFactor H u * W * signR H u - W‖ ≤
      (2 * (b : ℝ) + 1) ^ 2 * K * b / N := by
    rw [residual_eq h s.unit]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (signR_contraction h s.unit u)).trans
        (hP.norm_conj_bandCutoff_sub_le s.unit s.forward s.back s.nonneg s.right hN))
  have e := (applied_le _ x).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  rw [map_sub, map_mul, map_mul, _root_.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp] at e
  rw [add_mul, ← dist_eq_norm]
  have f := hP.norm_bandCutoff_sub_le N support
  rw [← dist_eq_norm] at f e
  exact (dist_triangle _ (T W x) _).trans (add_le_add e f)

theorem norm_signR_sub_le (h : H.IsHermitian) (hu : IsUnit H) (pos : 0 < u)
    (x y : EuclideanSpace ℂ ι) :
    ‖T (signR H u) x - y‖ ≤ 2 / u * ‖T (signFactor H u) y - x‖ := by
  have eq : T (signR H u) (T (signFactor H u) y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, signR_left h hu, map_one]
    rfl
  have e := (applied_le (signR H u) (T (signFactor H u) y - x)).trans
    (mul_le_mul_of_nonneg_right (norm_signR_le h hu pos) (norm_nonneg _))
  rw [map_sub, eq, norm_sub_rev] at e
  exact e

end
end Lean4QIntegrability.MatrixPath
