module

public import Lean4QIntegrability.Core.Blockade.SectionBands
public import Lean4QIntegrability.Core.Blockade.SectionSplit
public import Lean4QIntegrability.Core.Blockade.SignedFlip
public import Lean4QIntegrability.Core.Blockade.SplitBand
public import Lean4QIntegrability.Core.Blockade.SplitLogBound
public import Lean4QIntegrability.Core.Matrix.LogSlopeApprox
public import Lean4QIntegrability.Core.Quasilocal.ApproxPicard

/-! # Approximation of one logarithmic site contribution on the even rings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Set Filter MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation (name := splitLogApproxAction) "act" => Matrix.toEuclideanCLM (𝕜 := ℂ)

private def direction (d : ℤ) (L : ℕ) (u : ℝ) : Phys .periodic L :=
  if h : 0 < L then splitPositiveTerm (signedSite d h) u else 0

private def siteRatio (d : ℤ) (L : ℕ) (u : ℝ) : Phys .periodic L :=
  direction d L u * (splitPositive (evenFlips L) (oddFlips L) u)⁻¹

private def logContribution (d : ℤ) (L : ℕ) (u : ℝ) : Phys .periodic L :=
  logVelocity (splitPositive (evenFlips L) (oddFlips L) u) (siteRatio d L u)

private theorem approximable_siteRatio (d : ℤ) (u : ℝ) :
    Approximable evenLengths bridgeSections (fun L => hsVector (siteRatio d L u)) := by
  have localF := mem_bridgeSections_signedFlip d
  have tower (v : ℝ) := ((preservesSections_evenFlips (u / 2)).comp
    (preservesSections_oddFlips v)).mem sectionTransfer_bridge localF
  have h := Approximable.of_mem (l := evenLengths) (bridgeSections.add_mem (tower 0) (tower u))
  refine (h.smul ((1 / 2 : ℝ) : ℂ)).congr ?_
  filter_upwards [eventually_evenLengths, eventually_room 0] with L even room
  have lt : 0 < L := by omega
  simp only [Pi.smul_apply, Pi.add_apply, signedFlip_apply d lt, siteRatio, direction,
    dite_eq_left lt,
    splitPositiveTerm_right _ even, hsAd_hsVector, ← hsVector_add,
    twoLayerFlip, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [← hsVector_smul, Complex.coe_smul]

private theorem inverse_siteRatio (d : ℤ) (L : ℕ) (u : ℝ) :
    act (hsAd (splitPositive (evenFlips L) (oddFlips L) u))⁻¹ (hsVector (siteRatio d L u)) =
      hsVector ((splitPositive (evenFlips L) (oddFlips L) u)⁻¹ * direction d L u) := by
  let A := splitPositive (evenFlips L) (oddFlips L) u
  have ha : IsUnit A := (splitPositive_posDef _ _ _).isStrictlyPositive.isUnit
  have det := (Matrix.isUnit_iff_isUnit_det A).mp ha
  rw [← hsAd_inv ha, hsAd_hsVector, Matrix.nonsing_inv_nonsing_inv _ det]
  change hsVector (A⁻¹ * (direction d L u * A⁻¹) * A) = _
  rw [Matrix.mul_assoc A⁻¹, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ det, mul_one]

private theorem velocity_action (d : ℤ) (L : ℕ) (u : ℝ) :
    act (cfc logSlope (hsAd (splitPositive (evenFlips L) (oddFlips L) u)))
      (hsVector (siteRatio d L u)) = hsVector (logContribution d L u) :=
  toEuclideanLin_hsVector _ (vec_logVelocity _ _).symm

private theorem hsVector_norm_le {L : ℕ} (X : Phys .periodic L) : ‖hsVector X‖ ≤ ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_hsVector_sq]
  exact Physical.hsSquared_le_opNorm_sq X

private theorem site_bounds (d : ℤ) {L : ℕ} (even : Even L) (pos : 0 < L) (u : ℝ) :
    ‖hsVector (siteRatio d L u)‖ ≤ Real.exp (28 * |u|) ∧
      ‖hsVector ((splitPositive (evenFlips L) (oddFlips L) u)⁻¹ * direction d L u)‖ ≤
        Real.exp (28 * |u|) := by
  rw [siteRatio, direction, dite_eq_left pos]
  exact ⟨(hsVector_norm_le _).trans (splitPositiveTerm_right_norm _ even _),
    (hsVector_norm_le _).trans (splitPositiveTerm_left_norm _ even _)⟩

private theorem approximable_logContribution (d : ℤ) (u : ℝ) :
    Approximable evenLengths bridgeSections (fun L => hsVector (logContribution d L u)) := by
  let H (L : ℕ) := hsAd (splitProduct (evenFlips L) (oddFlips L) u)
  have eq (L : ℕ) : H L * star (H L) = hsAd (splitPositive (evenFlips L) (oddFlips L) u) := by
    simp only [H, splitPositive, star_eq_conjTranspose, hsAd_mul_conjTranspose]
  have valid : ∀ᶠ L in evenLengths,
      BandSimilarity (centeredBridgeBlocks L) 2 (H L) (Real.exp (48 * |u|)) :=
    eventually_evenLengths.mono fun _ even => split_bandSimilarity even le_rfl
  have inv : ∀ᶠ L in evenLengths,
      ‖act (H L * star (H L))⁻¹ (hsVector (siteRatio d L u))‖ ≤ Real.exp (28 * |u|) := by
    filter_upwards [eventually_evenLengths, eventually_room 0] with L even room
    rw [eq, inverse_siteRatio]
    exact (site_bounds d even (by omega) u).2
  have h := sectionBands_bridge.approximable_logSlope_mul_star localProjections_bridge
    innerLimits_bridgeSections (preservesSections_splitProduct u)
    (preservesSections_splitProduct_adjoint u) valid (approximable_siteRatio d u) inv
  refine h.congr (Eventually.of_forall fun L => ?_)
  change act (cfc logSlope (H L * star (H L))) _ = _
  rw [eq, velocity_action]

private theorem norm_logContribution_le (d : ℤ) {L : ℕ} (even : Even L) (pos : 0 < L)
    {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) t) :
    ‖hsVector (logContribution d L u)‖ ≤ 5 * Real.exp (28 * t) := by
  obtain ⟨a, b⟩ := site_bounds d even pos u
  have e := Real.exp_le_exp.mpr (show 28 * |u| ≤ 28 * t by
    rw [abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left hu.2 (by norm_num))
  rw [← velocity_action]
  refine (norm_logSlope_apply_le (hsAd_posDef (splitPositive_posDef _ _ _)) _).trans ?_
  rw [inverse_siteRatio]
  linarith

private theorem continuous_logContribution (d : ℤ) {L : ℕ} (pos : 0 < L) :
    Continuous (logContribution d L) := by
  have hd := (contDiff_splitProduct (evenFlips L) (oddFlips L)).continuous
  have hs : Continuous (splitPositive (evenFlips L) (oddFlips L)) := hd.mul hd.star
  have ht : Continuous (direction d L) := by
    have e : direction d L = splitPositiveTerm (signedSite d pos) := by
      funext u
      exact dite_eq_left pos
    rw [e]
    exact continuous_splitPositiveTerm _
  have hi : Continuous (fun u => (splitPositive (evenFlips L) (oddFlips L) u)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    rw [continuous_iff_continuousAt]
    intro u
    have inv : ContinuousAt Ring.inverse (splitPositive (evenFlips L) (oddFlips L) u) :=
      NormedRing.inverse_continuousAt (splitPositive_posDef (evenFlips L)
        (oddFlips L) u).isStrictlyPositive.isUnit.unit
    exact inv.comp hs.continuousAt
  exact continuous_logVelocity hs (splitPositive_posDef _ _) (ht.mul hi)

private def siteColumn (L : ℕ) : Phys .periodic L →L[ℂ] HSFiber L :=
  (hsVectorEquiv L).toLinearMap.toContinuousLinearMap

/-- Logarithmic site contribution at a fixed signed displacement, extended
by zero on the empty ring. -/
def signedSplitLogTerm (d : ℤ) (t : ℝ) (L : ℕ) : Phys .periodic L :=
  if h : 0 < L then splitLogTerm (signedSite d h) t else 0

theorem signedSplitLogTerm_apply (d : ℤ) (t : ℝ) {L : ℕ} (h : 0 < L) :
    signedSplitLogTerm d t L = splitLogTerm (signedSite d h) t := by
  rw [signedSplitLogTerm, dite_eq_left h]

private theorem column_eq_integral (d : ℤ) {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (pos : 0 < L) :
    hsVector (signedSplitLogTerm d t L) =
      ((t⁻¹ : ℝ) : ℂ) • ∫ u in (0 : ℝ)..t, hsVector (logContribution d L u) := by
  have e : signedSplitLogTerm d t L = t⁻¹ • ∫ u in (0 : ℝ)..t, logContribution d L u := by
    simp only [signedSplitLogTerm_apply d t pos, splitLogTerm, averagedLogTerm,
      logContribution, siteRatio, direction, dite_eq_left pos]
  rw [e, ← Complex.coe_smul, hsVector_smul]
  refine congrArg (_ • ·) ?_
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  have hf := ((continuous_logContribution d pos).intervalIntegrable (μ := volume) 0 t).1
  exact ((siteColumn L).integral_comp_comm hf).symm

/-- A single site in the logarithm has a norm approximation by common
sections at every nonnegative step, including a displacement across the seam. -/
theorem approximable_signedSplitLogTerm (d : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    Approximable evenLengths bridgeSections (fun L => hsVector (signedSplitLogTerm d t L)) := by
  let f (L : ℕ) (u : ℝ) := hsVector (logContribution d L u)
  have cont : ∀ᶠ L in evenLengths, ContinuousOn (f L) (Icc 0 t) := by
    filter_upwards [eventually_room 0] with L h
    exact ((siteColumn L).continuous.comp
      (continuous_logContribution d (by omega : 0 < L))).continuousOn
  have dom : ∀ᶠ L in evenLengths, ∀ u ∈ Icc 0 t, ‖f L u‖ ≤ 5 * Real.exp (28 * t) := by
    filter_upwards [eventually_evenLengths, eventually_room 0] with L even room u hu
    exact norm_logContribution_le d even (by omega) hu
  have a := localProjections_bridge.approximable_intervalIntegral innerLimits_bridgeSections
    cont dom (fun u _ => approximable_logContribution d u) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  refine (a.smul ((t⁻¹ : ℝ) : ℂ)).congr ?_
  filter_upwards [eventually_room 0] with L h
  exact (column_eq_integral d ht (by omega : 0 < L)).symm

/-- Nonnegative offsets can equivalently be used directly as `Fin L`
indices once the ring is long enough. -/
theorem approximable_splitLogTerm (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Approximable evenLengths bridgeSections (fun L =>
      hsVector (if h : d < L then splitLogTerm ⟨d, h⟩ t else 0)) := by
  refine (approximable_signedSplitLogTerm d ht).congr ?_
  filter_upwards [eventually_room d] with L room
  have lt : d < L := by omega
  rw [dite_eq_left lt, signedSplitLogTerm_apply d t (by omega : 0 < L), signedSite_nat d lt]

end
end Lean4QIntegrability.Blockade
