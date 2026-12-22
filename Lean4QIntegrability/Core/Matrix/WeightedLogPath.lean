module

public import Lean4QIntegrability.Core.Matrix.WeightedLog
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-! # Pathwise weighted estimates for positive matrix logarithms -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℝ → Matrix ι ι ℂ}
  {V : Matrix (ι × ι) (ι × ι) ℂ} {I : Set ℝ} {a b t R L : ℝ}

/-- A fixed weight satisfying the perturbation bound on the entire
interval controls the difference of the endpoint logarithms. -/
theorem weighted_vec_log_sub_le (hs : Continuous S) (hp : ∀ u, (S u).PosDef)
    (hV : IsUnit V) (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I)
    (d : ∀ u ∈ I, DifferentiableAt ℝ S u)
    (small : ∀ u ∈ I, ‖(CFC.sqrt (hsAd (S u)))⁻¹ *
      (V * hsAd (S u) * V⁻¹ - hsAd (S u)) * (CFC.sqrt (hsAd (S u)))⁻¹‖ ≤ 1 / 2)
    (right : ∀ u ∈ I, ‖WithLp.toLp 2 (V *ᵥ (deriv S u * (S u)⁻¹).vec)‖ ≤ R)
    (left : ∀ u ∈ I, ‖WithLp.toLp 2 (V *ᵥ ((S u)⁻¹ * deriv S u).vec)‖ ≤ L) :
    ‖WithLp.toLp 2 (V *ᵥ (CFC.log (S b) - CFC.log (S a)).vec)‖ ≤
      (2 * R + 3 * L) * |b - a| := by
  let F : Matrix ι ι ℂ →ₗ[ℝ] EuclideanSpace ℂ (ι × ι) :=
    { toFun := fun M => WithLp.toLp 2 (V *ᵥ M.vec)
      map_add' := by intro M N; rw [vec_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := by
        intro r M
        rw [vec_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
        rfl }
  let f := fun u => F (CFC.log (S u))
  let f' := fun u => F (logVelocity (S u) (deriv S u * (S u)⁻¹))
  have df (u) (hu : u ∈ I) : HasDerivWithinAt f (f' u) I u :=
    (F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_log hs hp (d u hu).hasDerivAt)).hasDerivWithinAt
  have bd (u) (hu : u ∈ I) : ‖f' u‖ ≤ 2 * R + 3 * L :=
    (weighted_vec_logVelocity_le (hp u) hV (small u hu) (deriv S u)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (right u hu) (by norm_num))
        (mul_le_mul_of_nonneg_left (left u hu) (by norm_num)))
  have est := hI.norm_image_sub_le_of_norm_hasDerivWithin_le df bd ha hb
  rw [Real.norm_eq_abs] at est
  change ‖F (CFC.log (S b) - CFC.log (S a))‖ ≤ _
  rw [map_sub]
  exact est

/-- For a path starting at the identity the bound is uniform after division by
the step. At step zero the expression uses the totalized field inverse. -/
theorem weighted_vec_log_normalized_le (hs : Continuous S) (hp : ∀ u, (S u).PosDef)
    (hV : IsUnit V) (ht : 0 ≤ t) (hzero : S 0 = 1)
    (d : ∀ u ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ S u)
    (small : ∀ u ∈ Icc (0 : ℝ) t, ‖(CFC.sqrt (hsAd (S u)))⁻¹ *
      (V * hsAd (S u) * V⁻¹ - hsAd (S u)) * (CFC.sqrt (hsAd (S u)))⁻¹‖ ≤ 1 / 2)
    (right : ∀ u ∈ Icc (0 : ℝ) t, ‖WithLp.toLp 2 (V *ᵥ (deriv S u * (S u)⁻¹).vec)‖ ≤ R)
    (left : ∀ u ∈ Icc (0 : ℝ) t, ‖WithLp.toLp 2 (V *ᵥ ((S u)⁻¹ * deriv S u).vec)‖ ≤ L) :
    ‖WithLp.toLp 2 (V *ᵥ (t⁻¹ • CFC.log (S t)).vec)‖ ≤ 2 * R + 3 * L := by
  have start : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have est := weighted_vec_log_sub_le hs hp hV (convex_Icc 0 t) start
    (right_mem_Icc.mpr ht) d small right left
  rw [hzero, CFC.log_one, sub_zero, sub_zero, abs_of_nonneg ht] at est
  rw [vec_smul, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht)]
  rcases ht.eq_or_lt with he | pos
  · have hr := (norm_nonneg _).trans (right _ start)
    have hl := (norm_nonneg _).trans (left _ start)
    rw [← he, _root_.inv_zero, zero_mul]
    exact add_nonneg (mul_nonneg (by norm_num) hr) (mul_nonneg (by norm_num) hl)
  exact (mul_le_mul_of_nonneg_left est (inv_nonneg.mpr ht)).trans_eq
    (by rw [mul_comm _ t, inv_mul_cancel_left₀ pos.ne'])

end
end Lean4QIntegrability.MatrixPath
