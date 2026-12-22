module

public import Lean4QIntegrability.Core.Matrix.SignIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Resolvent differences on the compactified imaginary axis -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

variable {K : Matrix ι ι ℂ}

/-- A compact parametrization of the upper imaginary axis. -/
def signFactor (H : Matrix ι ι ℂ) (u : ℝ) : Matrix ι ι ℂ :=
  (1 - u) • H + ((u : ℂ) * Complex.I) • 1

def signR (H : Matrix ι ι ℂ) (u : ℝ) : Matrix ι ι ℂ :=
  (signFactor H u)⁻¹

omit [Fintype ι] in
theorem star_signFactor (h : H.IsHermitian) (u : ℝ) :
    star (signFactor H u) = (1 - u) • H - ((u : ℂ) * Complex.I) • 1 := by
  simp only [signFactor, star_add, star_smul, star_trivial, h.isSelfAdjoint.star_eq,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    (show star (1 : Matrix ι ι ℂ) = 1 from Matrix.conjTranspose_one), mul_neg,
    neg_smul, sub_eq_add_neg]

theorem signFactor_mul_star (h : H.IsHermitian) (u : ℝ) :
    signFactor H u * star (signFactor H u) = signDenom H u := by
  have hc := ((Commute.one_right H).smul_left (1 - u)).smul_right ((u : ℂ) * Complex.I)
  rw [star_signFactor h, signFactor, ← hc.sq_sub_sq, smul_pow, smul_pow, one_pow, mul_pow,
    Complex.I_sq, mul_neg_one, neg_smul, sub_neg_eq_add, ← Complex.ofReal_pow,
    Complex.coe_smul, signDenom]

theorem star_mul_signFactor (h : H.IsHermitian) (u : ℝ) :
    star (signFactor H u) * signFactor H u = signDenom H u := by
  have hc := ((Commute.one_right H).smul_left (1 - u)).smul_right ((u : ℂ) * Complex.I)
  rw [← signFactor_mul_star h, star_signFactor h, signFactor]
  exact ((Commute.refl _).sub_right hc).add_left (hc.symm.sub_right (Commute.refl _)) |>.symm.eq

theorem signFactor_isUnit (h : H.IsHermitian) (unit : IsUnit H) (u : ℝ) :
    IsUnit (signFactor H u) := by
  have ok := signDenom_isUnit h unit u
  rw [← signFactor_mul_star h, isUnit_iff_isUnit_det, det_mul] at ok
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left ok)

theorem star_signR (H : Matrix ι ι ℂ) (u : ℝ) :
    star (signR H u) = (star (signFactor H u))⁻¹ :=
  conjTranspose_nonsing_inv _

theorem signR_mul_star (h : H.IsHermitian) (u : ℝ) :
    signR H u * star (signR H u) = (signDenom H u)⁻¹ := by
  rw [star_signR, signR, ← Matrix.mul_inv_rev, star_mul_signFactor h]

theorem star_mul_signR (h : H.IsHermitian) (u : ℝ) :
    star (signR H u) * signR H u = (signDenom H u)⁻¹ := by
  rw [star_signR, signR, ← Matrix.mul_inv_rev, signFactor_mul_star h]

theorem signR_add_star (h : H.IsHermitian) (unit : IsUnit H) (u : ℝ) :
    signR H u + star (signR H u) =
      (2 * (1 - u)) • (H * (signDenom H u)⁻¹) := by
  have hf : signFactor H u * signR H u = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h unit u))
  have hg : star (signFactor H u) * star (signR H u) = 1 := by
    rw [star_signR]
    exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h unit u).star)
  have sum : star (signFactor H u) + signFactor H u = (2 * (1 - u)) • H := by
    rw [star_signFactor h, signFactor, sub_add_add_cancel, ← add_smul, two_mul]
  rw [← Matrix.smul_mul, ← sum, Matrix.add_mul, ← star_mul_signR h,
    ← Matrix.mul_assoc, hg, Matrix.one_mul, star_mul_signR h, ← signR_mul_star h,
    ← Matrix.mul_assoc, hf, Matrix.one_mul]

theorem signR_sub (h : H.IsHermitian) (k : K.IsHermitian)
    (hu : IsUnit H) (ku : IsUnit K) (u : ℝ) :
    signR H u - signR K u = (1 - u) • (signR H u * (K - H) * signR K u) := by
  have diff : signFactor K u - signFactor H u = (1 - u) • (K - H) := by
    rw [signFactor, signFactor, add_sub_add_right_eq_sub, smul_sub]
  conv_lhs =>
    rw [signR, signR, Matrix.inv_sub_inv (iff_of_true
      (signFactor_isUnit h hu u) (signFactor_isUnit k ku u)), diff, Matrix.mul_smul,
      Matrix.smul_mul]
  rfl

/-- This kernel is linear in the direction and uniformly regular at the
endpoints for every fixed pair of invertible Hermitian matrices. -/
def signVariation (H K X : Matrix ι ι ℂ) (u : ℝ) : Matrix ι ι ℂ :=
  (-(1 / 2) : ℝ) •
    (signR H u * X * signR K u + star (signR K u) * X * star (signR H u))

theorem signVariation_smul (H K X : Matrix ι ι ℂ) (u a : ℝ) :
    signVariation H K (a • X) u = a • signVariation H K X u := by
  simp only [signVariation, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  rw [smul_comm]

theorem signVariation_sub (h : H.IsHermitian) (k : K.IsHermitian)
    (hu : IsUnit H) (ku : IsUnit K) {u : ℝ} (ne : u ≠ 1) :
    H * (signDenom H u)⁻¹ - K * (signDenom K u)⁻¹ = signVariation H K (H - K) u := by
  have step := signR_sub h k hu ku u
  have adj := congrArg star step
  simp only [star_sub, star_smul, star_trivial, star_mul, k.isSelfAdjoint.star_eq,
    h.isSelfAdjoint.star_eq, Matrix.mul_assoc] at adj
  have both := congrArg₂ (· + ·) step adj
  rw [sub_add_sub_comm, signR_add_star h hu, signR_add_star k ku, ← smul_sub,
    ← smul_add, mul_comm (2 : ℝ), mul_smul] at both
  have two := smul_right_injective (Matrix ι ι ℂ) (sub_ne_zero.mpr ne.symm) both
  rw [signVariation, ← neg_sub K H]
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, smul_neg, neg_smul, neg_neg,
    ← Matrix.mul_assoc] at two ⊢
  rw [← two, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

theorem continuous_signR {α : Type*} [TopologicalSpace α] {S : α → Matrix ι ι ℂ}
    {u : α → ℝ} (hs : Continuous S) (hc : Continuous u) (h : ∀ x, (S x).IsHermitian)
    (unit : ∀ x, IsUnit (S x)) : Continuous (fun x => signR (S x) (u x)) := by
  have cont : Continuous (fun x => signFactor (S x) (u x)) := by
    unfold signFactor
    fun_prop
  simp only [signR, Matrix.nonsing_inv_eq_ringInverse]
  rw [continuous_iff_continuousAt]
  intro x
  have hi := differentiableAt_inverse (𝕜 := ℝ) (signFactor_isUnit (h x) (unit x) (u x))
  exact hi.continuousAt.tendsto.comp (cont.tendsto x)

theorem continuous_signVariation {α : Type*} [TopologicalSpace α]
    {S T X : α → Matrix ι ι ℂ} {u : α → ℝ}
    (hs : Continuous S) (ht : Continuous T) (hx : Continuous X) (hc : Continuous u)
    (h : ∀ x, (S x).IsHermitian) (k : ∀ x, (T x).IsHermitian)
    (hu : ∀ x, IsUnit (S x)) (ku : ∀ x, IsUnit (T x)) :
    Continuous (fun x => signVariation (S x) (T x) (X x) (u x)) := by
  have a := continuous_signR hs hc h hu
  have b := continuous_signR ht hc k ku
  exact (continuous_const (y := (-(1 / 2) : ℝ))).smul
    (((a.mul hx).mul b).add ((b.star.mul hx).mul a.star))

private theorem integrable_sign (h : H.IsHermitian) (hu : IsUnit H) :
    IntegrableOn (fun u => H * (signDenom H u)⁻¹) (Icc (0 : ℝ) 1) volume := by
  have r := continuous_signR continuous_const continuous_id (fun _ : ℝ => h) (fun _ => hu)
  simp_rw [← star_mul_signR h]
  exact (continuous_const.mul (r.star.mul r)).continuousOn.integrableOn_compact isCompact_Icc

/-- The exact two-point identity for the sign. -/
theorem matrixSign_sub (h : H.IsHermitian) (k : K.IsHermitian)
    (hu : IsUnit H) (ku : IsUnit K) :
    (Real.pi / 2) • (matrixSign H - matrixSign K) =
      ∫ u in Icc (0 : ℝ) 1, signVariation H K (H - K) u := by
  rw [smul_sub, ← integral_sign h hu, ← integral_sign k ku,
    ← integral_sub (integrable_sign h hu) (integrable_sign k ku),
    integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hmem =>
    signVariation_sub h k hu ku hmem.2.ne

end
end Lean4QIntegrability.MatrixPath
