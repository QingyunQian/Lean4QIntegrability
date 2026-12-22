module

public import Lean4QIntegrability.Core.Matrix.WeightedLogPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Lean4QIntegrability.Core.Matrix.Intertwining

/-! # Directional contributions to an averaged logarithm

Split the velocity of a positive path before integrating its logarithmic
differential. Each direction may then be tested against its own weight. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {S X : ℝ → Matrix ι ι ℂ} {V : Matrix (ι × ι) (ι × ι) ℂ} {t R L : ℝ}

/-- Average the logarithmic differential along the velocity direction `X`.
`X` is a contribution to the original derivative, before multiplication by
the inverse of `S`. -/
def averagedLogTerm (S X : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  t⁻¹ • ∫ u in (0 : ℝ)..t, logVelocity (S u) (X u * (S u)⁻¹)

private theorem continuous_segment_inverse (hs : Continuous S) (hp : ∀ u, (S u).PosDef) :
    Continuous (fun u => (S u)⁻¹) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  rw [continuous_iff_continuousAt]
  intro u
  have inv : ContinuousAt Ring.inverse (S u) :=
    NormedRing.inverse_continuousAt (hp u).isStrictlyPositive.isUnit.unit
  exact inv.comp hs.continuousAt

theorem continuous_logVelocity (hs : Continuous S) (hp : ∀ u, (S u).PosDef)
    (hx : Continuous X) : Continuous (fun u => logVelocity (S u) (X u)) := by
  have inv := continuous_segment_inverse hs hp
  have had : Continuous (fun u => hsAd (S u)) := by
    apply continuous_matrix
    intro i j
    exact (inv.matrix_elem j.1 i.1).mul (hs.matrix_elem i.2 j.2)
  have hc : Continuous (fun u => cfc logSlope (hsAd (S u))) := by
    refine had.cfc_of_mem_nhdsSet logSlope (isOpen_Ioi.mem_nhdsSet.mpr ?_)
      (fun u => (hsAd_posDef (hp u)).isHermitian.isSelfAdjoint) continuousOn_logSlope
    exact iUnion_subset fun u _ hz => (hsAd_posDef (hp u)).isStrictlyPositive.spectrum_pos hz
  have hvec : Continuous (fun u => (X u).vec) := continuous_pi fun i => hx.matrix_elem i.2 i.1
  exact continuous_matrix fun i j => (continuous_apply (j, i)).comp (hc.matrix_mulVec hvec)

/-- The directional averages sum to the full normalized logarithm.
No estimate on the total velocity is needed. -/
theorem sum_averagedLogTerm [Fintype κ] (hs : Continuous S) (hp : ∀ u, (S u).PosDef)
    (ht : 0 ≤ t) (hzero : S 0 = 1) (d : ∀ u ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ S u)
    {Y : κ → ℝ → Matrix ι ι ℂ} (hy : ∀ j, Continuous (Y j))
    (split : ∀ u ∈ Icc (0 : ℝ) t, ∑ j, Y j u = deriv S u) :
    ∑ j, averagedLogTerm S (Y j) t = t⁻¹ • CFC.log (S t) := by
  let F j u := logVelocity (S u) (Y j u * (S u)⁻¹)
  have hc (j) : Continuous (F j) :=
    continuous_logVelocity hs hp ((hy j).mul (continuous_segment_inverse hs hp))
  have df (u) (hu : u ∈ uIcc (0 : ℝ) t) :
      HasDerivAt (fun v => CFC.log (S v)) (∑ j, F j u) u := by
    rw [uIcc_of_le ht] at hu
    have eq : ∑ j, F j u = logVelocity (S u) (deriv S u * (S u)⁻¹) := by
      apply Matrix.vec_inj.mp
      rw [← split u hu, Matrix.sum_mul, vec_logVelocity, vec_sum, vec_sum, Matrix.mulVec_sum]
      rfl
    rw [eq]
    exact hasDerivAt_log hs hp (d u hu).hasDerivAt
  have int : IntervalIntegrable (fun u => ∑ j, F j u) volume 0 t :=
    (continuous_finsetSum _ fun j _ => hc j).intervalIntegrable _ _
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt df int
  rw [hzero, CFC.log_one, sub_zero,
    intervalIntegral.integral_finsetSum (f := F) (fun j _ => (hc j).intervalIntegrable _ _)] at eq
  simp only [averagedLogTerm, ← Finset.smul_sum]
  exact congrArg (t⁻¹ • ·) eq

/-- One direction only. Neither the size of the family nor the speed of
the full path occurs on the right-hand side. -/
theorem weighted_vec_averagedLogTerm_le (hs : Continuous S) (hp : ∀ u, (S u).PosDef)
    (hx : Continuous X) (hV : IsUnit V) (ht : 0 ≤ t)
    (small : ∀ u ∈ Icc (0 : ℝ) t, ‖(CFC.sqrt (hsAd (S u)))⁻¹ *
      (V * hsAd (S u) * V⁻¹ - hsAd (S u)) * (CFC.sqrt (hsAd (S u)))⁻¹‖ ≤ 1 / 2)
    (right : ∀ u ∈ Icc (0 : ℝ) t, ‖WithLp.toLp 2 (V *ᵥ (X u * (S u)⁻¹).vec)‖ ≤ R)
    (left : ∀ u ∈ Icc (0 : ℝ) t, ‖WithLp.toLp 2 (V *ᵥ ((S u)⁻¹ * X u).vec)‖ ≤ L) :
    ‖WithLp.toLp 2 (V *ᵥ (averagedLogTerm S X t).vec)‖ ≤ 2 * R + 3 * L := by
  let F : Matrix ι ι ℂ →ₗ[ℝ] EuclideanSpace ℂ (ι × ι) :=
    { toFun := fun M => WithLp.toLp 2 (V *ᵥ M.vec)
      map_add' := by intro M N; rw [vec_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := by
        intro r M
        rw [vec_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
        rfl }
  let G u := logVelocity (S u) (X u * (S u)⁻¹)
  have int : IntervalIntegrable G volume 0 t :=
    (continuous_logVelocity hs hp
      (hx.mul (continuous_segment_inverse hs hp))).intervalIntegrable _ _
  have bd (u) (hu : u ∈ uIoc (0 : ℝ) t) : ‖F.toContinuousLinearMap (G u)‖ ≤ 2 * R + 3 * L := by
    rw [uIoc_of_le ht] at hu
    have hm := Ioc_subset_Icc_self hu
    exact (weighted_vec_logVelocity_le (hp u) hV (small u hm) (X u)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (right u hm) (by norm_num))
        (mul_le_mul_of_nonneg_left (left u hm) (by norm_num)))
  have est := intervalIntegral.norm_integral_le_of_norm_le_const bd
  rw [F.toContinuousLinearMap.intervalIntegral_comp_comm int, sub_zero, abs_of_nonneg ht] at est
  change ‖F.toContinuousLinearMap (t⁻¹ • ∫ u in (0 : ℝ)..t, G u)‖ ≤ _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht)]
  rcases ht.eq_or_lt with he | pos
  · have hr := (norm_nonneg _).trans (right 0 ⟨le_rfl, ht⟩)
    have hl := (norm_nonneg _).trans (left 0 ⟨le_rfl, ht⟩)
    rw [← he, _root_.inv_zero, zero_mul]
    exact add_nonneg (mul_nonneg (by norm_num) hr) (mul_nonneg (by norm_num) hl)
  exact (mul_le_mul_of_nonneg_left est (inv_nonneg.mpr ht)).trans_eq
    (by rw [mul_comm _ t, inv_mul_cancel_left₀ pos.ne'])

/-- Uniform bound in the normalized Hilbert–Schmidt scale, written without
division by the square root of the matrix dimension. -/
theorem weighted_vec_averagedLogTerm_normalized_le
    (hs : Continuous S) (hp : ∀ u, (S u).PosDef)
    (hx : Continuous X) (hV : IsUnit V) (ht : 0 ≤ t)
    (small : ∀ u ∈ Icc (0 : ℝ) t, ‖(CFC.sqrt (hsAd (S u)))⁻¹ *
      (V * hsAd (S u) * V⁻¹ - hsAd (S u)) * (CFC.sqrt (hsAd (S u)))⁻¹‖ ≤ 1 / 2)
    (right : ∀ u ∈ Icc (0 : ℝ) t,
      ‖WithLp.toLp 2 (V *ᵥ (X u * (S u)⁻¹).vec)‖ ≤ Real.sqrt (Fintype.card ι) * R)
    (left : ∀ u ∈ Icc (0 : ℝ) t,
      ‖WithLp.toLp 2 (V *ᵥ ((S u)⁻¹ * X u).vec)‖ ≤ Real.sqrt (Fintype.card ι) * L) :
    ‖WithLp.toLp 2 (V *ᵥ (averagedLogTerm S X t).vec)‖ ≤
      Real.sqrt (Fintype.card ι) * (2 * R + 3 * L) := by
  refine (weighted_vec_averagedLogTerm_le hs hp hx hV ht small right left).trans_eq ?_
  ring

/-- Equivariance of the logarithmic differential under an invertible
change of basis preserving the positive matrix. -/
theorem intertwine_logVelocity {A U Y Z : Matrix ι ι ℂ}
    (hp : A.PosDef) (unit : IsUnit U) (comm : Commute U A) (eq : U * Y = Z * U) :
    U * logVelocity A Y = logVelocity A Z * U := by
  have h := (hsAd_posDef hp).isHermitian
  have aux : hsAd A * hsAd U = hsAd U * hsAd A := by
    rw [← hsAd_mul, ← hsAd_mul, comm.eq]
  have c := intertwine_cfc h h aux logSlope
  have inv := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp unit)
  have inv' := Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp unit)
  have z : hsAd U *ᵥ Y.vec = Z.vec := by
    rw [hsAd_mulVec, eq, mul_assoc, inv, mul_one]
  have conj : U * logVelocity A Y * U⁻¹ = logVelocity A Z := by
    apply Matrix.vec_inj.mp
    rw [← hsAd_mulVec, vec_logVelocity, vec_logVelocity,
      Matrix.mulVec_mulVec, ← c, ← Matrix.mulVec_mulVec, z]
  rw [← conj, mul_assoc _ U⁻¹ U, inv', mul_one]

/-- A symmetry of the path takes one averaged contribution to the other. -/
theorem intertwine_averagedLogTerm {U : Matrix ι ι ℂ} {Y : ℝ → Matrix ι ι ℂ}
    (hs : Continuous S) (hp : ∀ u, (S u).PosDef) (hx : Continuous X) (hy : Continuous Y)
    (unit : IsUnit U) (comm : ∀ u, Commute U (S u)) (eq : ∀ u, U * X u = Y u * U)
    (ht : 0 ≤ t) :
    U * averagedLogTerm S X t = averagedLogTerm S Y t * U := by
  have inv := continuous_segment_inverse hs hp
  have hc : Continuous (fun u => logVelocity (S u) (X u * (S u)⁻¹)) :=
    continuous_logVelocity hs hp (hx.mul inv)
  have hc' : Continuous (fun u => logVelocity (S u) (Y u * (S u)⁻¹)) :=
    continuous_logVelocity hs hp (hy.mul inv)
  rw [averagedLogTerm, averagedLogTerm, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, Matrix.mul_smul, Matrix.smul_mul,
    ← integral_const_mul_of_integrable hc.integrableOn_Icc,
    ← integral_mul_const_of_integrable hc'.integrableOn_Icc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => intertwine_logVelocity
    (hp u) unit (comm u) ?_
  have hi : Commute U (S u)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_of_isUnit (hp u).isStrictlyPositive.isUnit]
    exact Commute.units_inv_right (comm u)
  rw [← mul_assoc, eq u, mul_assoc, hi.eq, ← mul_assoc]

end
end Lean4QIntegrability.MatrixPath
