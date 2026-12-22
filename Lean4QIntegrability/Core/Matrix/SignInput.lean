module

public import Lean4QIntegrability.Core.Matrix.ResolventTrial

/-! # Dimension-free domination on vectors in the common domain -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H R Q X : Matrix ι ι ℂ} {u c : ℝ}

local notation (name := signInputAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

/-- Bounds satisfied by the resolvent on either side of the real axis. -/
structure SignSide (H R : Matrix ι ι ℂ) (u : ℝ) : Prop where
  comm : Commute H R
  first : ‖(1 - u) • (H * R)‖ ≤ 1
  second : 0 < u → ‖R‖ ≤ 2 / u

theorem signSide_signR (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    SignSide H (signR H u) u :=
  ⟨signR_commute_of h hu (Commute.refl H) u, signR_contraction h hu u,
    norm_signR_le h hu⟩

namespace SignSide

theorem adjoint (s : SignSide H R u) (h : H.IsHermitian) : SignSide H (star R) u := by
  have t := congrArg star s.comm.eq.symm
  rw [star_mul, star_mul, h.isSelfAdjoint.star_eq] at t
  refine ⟨t, ?_, fun pos => by rw [norm_star]; exact s.second pos⟩
  rw [← norm_star, star_smul, star_trivial, star_mul, star_star,
    h.isSelfAdjoint.star_eq, ← s.comm.eq]
  exact s.first

theorem bound_left (s : SignSide H R u) (lt : u < 1) : ‖H * R‖ ≤ 1 / (1 - u) := by
  have e := s.first
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr lt), mul_comm] at e
  exact (le_div_iff₀ (sub_pos.mpr lt)).mpr e

theorem bound_small (s : SignSide H R u) (le : u ≤ 1 / 2) : ‖R * H‖ ≤ 2 := by
  rw [← s.comm.eq]
  have lt : u < 1 := by linarith
  exact (s.bound_left lt).trans ((div_le_iff₀ (sub_pos.mpr lt)).mpr (by linarith))

theorem bound_large (s : SignSide H R u) (le : 1 / 2 ≤ u) : ‖R‖ ≤ 4 := by
  have pos : 0 < u := by linarith
  exact (s.second pos).trans ((div_le_iff₀ pos).mpr (by linarith))

end SignSide

private theorem four_factor (A B D : Matrix ι ι ℂ) {a : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ c) (hd : ‖D‖ ≤ a) (v : EuclideanSpace ℂ ι) :
    ‖T (A * B * D) v‖ ≤ a * c * a * ‖v‖ := by
  have pos := (norm_nonneg _).trans ha
  have cp := (norm_nonneg _).trans hb
  have e := (T (A * B * D)).le_opNorm v
  rw [l2_opNorm_toEuclideanCLM] at e
  refine e.trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) pos)) hd
    (norm_nonneg _) (mul_nonneg pos cp)

/-- The common domain at both endpoints gives a constant majorant
on the entire interval. Near zero the inverse controls the input, and
near one the original matrix controls it. -/
theorem SignSide.norm_pair_apply (s : SignSide H R u) (t : SignSide H Q u)
    (hu : IsUnit H) (left : ‖H⁻¹ * X‖ ≤ c) (right : ‖X * H⁻¹‖ ≤ c)
    {v : EuclideanSpace ℂ ι} {D : ℝ} (up : ‖T H v‖ ≤ D) (down : ‖T H⁻¹ v‖ ≤ D) :
    ‖T (R * X * Q) v‖ ≤ 16 * c * D := by
  have hc := (norm_nonneg _).trans left
  have hd := (norm_nonneg _).trans up
  have unit := (isUnit_iff_isUnit_det H).mp hu
  rcases le_total u (1 / 2) with le | le
  · have e : (R * H) * (H⁻¹ * X) * (Q * H) * H⁻¹ = R * X * Q := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv H unit, Matrix.mul_one,
        Matrix.mul_nonsing_inv_cancel_left H _ unit]
    have z := four_factor _ _ _ (s.bound_small le) left (t.bound_small le) (T H⁻¹ v)
    rw [← mul_apply_eq_comp, ← map_mul, e] at z
    exact z.trans (mul_le_mul (by linarith) down (norm_nonneg _) (by positivity))
  have e : R * (X * H⁻¹) * Q * H = R * X * Q := by
    rw [Matrix.mul_assoc _ Q H, ← t.comm.eq]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left H _ unit]
  have z := four_factor _ _ _ (s.bound_large le) right (t.bound_large le) (T H v)
  rw [← mul_apply_eq_comp, ← map_mul, e] at z
  exact z.trans (mul_le_mul (by linarith) up (norm_nonneg _) (by positivity))

/-- Domination of the integrand for the sign function. -/
theorem norm_sign_integrand_apply (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ)
    {v : EuclideanSpace ℂ ι} {D : ℝ} (up : ‖T H v‖ ≤ D) (down : ‖T H⁻¹ v‖ ≤ D) :
    ‖T (H * (signDenom H u)⁻¹) v‖ ≤ 16 * D := by
  have one : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (Matrix ι ι ℂ) with sub | nontriv
    · rw [Subsingleton.elim (1 : Matrix ι ι ℂ) 0, norm_zero]
      norm_num
    exact CStarRing.norm_one.le
  have unit := (isUnit_iff_isUnit_det H).mp hu
  have s := signSide_signR h hu u
  have z := s.norm_pair_apply (X := H) (c := 1) (s.adjoint h) hu
    (by rwa [Matrix.nonsing_inv_mul H unit]) (by rwa [Matrix.mul_nonsing_inv H unit]) up down
  rwa [← s.comm.eq, Matrix.mul_assoc, signR_mul_star h, mul_one] at z

/-- Domination of the directional integrand, uniform even as the
extreme singular values of the underlying matrices vary. -/
theorem norm_signVariation_apply (h : H.IsHermitian) (hu : IsUnit H)
    (left : ‖H⁻¹ * X‖ ≤ c) (right : ‖X * H⁻¹‖ ≤ c) (u : ℝ)
    {v : EuclideanSpace ℂ ι} {D : ℝ} (up : ‖T H v‖ ≤ D) (down : ‖T H⁻¹ v‖ ≤ D) :
    ‖T (signVariation H H X u) v‖ ≤ 16 * c * D := by
  have s := signSide_signR h hu u
  have a := s.norm_pair_apply s hu left right up down
  have b := (s.adjoint h).norm_pair_apply (s.adjoint h) hu left right up down
  rw [signVariation, ← Complex.coe_smul, map_smul, _root_.smul_apply, map_add,
    _root_.add_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos
      (show (0 : ℝ) < 1 / 2 by norm_num)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

end
end Lean4QIntegrability.MatrixPath
