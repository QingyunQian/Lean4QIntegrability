module

public import Lean4QIntegrability.Core.Blockade.LayerStep
public import Lean4QIntegrability.Core.Blockade.LayerRate
public import Lean4QIntegrability.Core.Matrix.StepLimit
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Interchanging the step limit and the thermodynamic limit

The finite-size error bound is uniform over all positive steps. In
particular the positive-step limit at zero agrees with the unsplit
PXP variance. This concerns the continuous extension and does not
assign a new value to the zero-step logarithm. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open MatrixPath Physical Filter Topology
open scoped goldenRatio

variable {L : ℕ} {t : ℝ}

private theorem grow_double : Tendsto (fun n : ℕ => n + n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id

private theorem tendsto_bound {ι : Type*} {l : Filter ι} {len : ι → ℕ}
    (grow : Tendsto len l atTop) :
    Tendsto (fun i => (16 : ℝ) / len i) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grow)

/-- The named thermodynamic limit satisfies the same rate on every even
ring of at least eight sites, independently of the positive step. -/
theorem layerVariance_error (ht : 0 < t) (even : Even L) (large : 8 ≤ L) :
    |hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht.le) / L -
      layerVariance t| ≤ 16 / L := by
  obtain ⟨v, _, _, bound⟩ := exists_transported_flips_rate ht
  have lim := tendsto_layerVariance grow_double (Eventually.of_forall fun n => ⟨n, rfl⟩) ht
  have close : |layerVariance t - v| ≤ 0 := by
    apply le_of_tendsto_of_tendsto (lim.sub tendsto_const_nhds).abs (tendsto_bound grow_double)
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact bound _ ⟨n, rfl⟩ (by omega)
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp close)]
  exact bound L even large

private theorem continuousAt_zero : ContinuousAt layerVariance 0 := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  have half := half_pos pos
  have err := tendsto_bound grow_double
  have finite := tendsto_hsSquared_pxp_div.comp grow_double
  have near : ∀ᶠ n : ℕ in atTop,
      16 / ((n + n : ℕ) : ℝ) +
        |hsSquared (pxp .periodic (n + n)) / (n + n : ℕ) - 2 / (2 + φ)| < ε / 2 := by
    have c : Tendsto (fun _ : ℕ => 2 / (2 + φ)) atTop (𝓝 (2 / (2 + φ))) := tendsto_const_nhds
    have small := err.add (finite.sub c).abs
    exact small.eventually (gt_mem_nhds (by simpa using half))
  obtain ⟨n, hn, bound⟩ := ((eventually_ge_atTop 4).and near).exists
  let L := n + n
  have limit := (tendsto_scaled_log_splitPositive
    (evenFlips_hermitian L) (oddFlips_hermitian L)).div_const (L : ℝ)
  rw [evenFlips_add_oddFlips] at limit
  have small := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp limit (ε / 2) half)
  filter_upwards [small] with t ht
  rcases le_or_gt t 0 with h | h
  · simpa only [layerVariance_of_nonpos h, layerVariance_of_nonpos le_rfl, dist_self] using pos
  specialize ht h.ne'
  rw [Real.dist_eq, ← hsSquared_transportedLog _ _ h.le] at ht
  rw [Real.dist_eq, layerVariance_of_nonpos le_rfl]
  let x := hsSquared (transportedLog (evenFlips L) (oddFlips L) t h.le) / L
  let y := hsSquared (pxp .periodic L) / L
  have e : |layerVariance t - x| ≤ 16 / L := by
    rw [abs_sub_comm]
    exact layerVariance_error h ⟨n, rfl⟩ (by unfold L; omega)
  have a : |x - y| < ε / 2 := ht
  have b : 16 / (L : ℝ) + |y - 2 / (2 + φ)| < ε / 2 := bound
  apply (abs_sub_le _ x _).trans_lt
  linarith only [e, a, b, abs_sub_le x y (2 / (2 + φ))]

theorem continuous_layerVariance : Continuous layerVariance := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const (y := 2 / (2 + φ))).congr ?_
    filter_upwards [gt_mem_nhds ht] with r hr
    exact (layerVariance_of_nonpos (le_of_lt hr)).symm
  · exact continuousAt_zero
  · exact continuousAt_layerVariance_of_pos ht

/-- The right limit at zero is the unsplit PXP variance. -/
theorem tendsto_layerVariance_zero :
    Tendsto layerVariance (𝓝[>] 0) (𝓝 (2 / (2 + φ))) := by
  rw [← layerVariance_of_nonpos (le_refl (0 : ℝ))]
  exact continuous_layerVariance.continuousAt.continuousWithinAt

theorem tendsto_layerVariance_atTop :
    Tendsto layerVariance atTop (𝓝 (⨆ t, layerVariance t)) := by
  apply tendsto_atTop_ciSup layerVariance_monotone
  exact ⟨4 / (2 + φ), by rintro _ ⟨t, rfl⟩; exact (layerVariance_bounds t).2⟩

/-- Even lengths may tend to infinity simultaneously with a varying
positive step. In particular the limiting step may be zero. -/
theorem tendsto_transported_flips_of_step {ι : Type*} {l : Filter ι} {len : ι → ℕ}
    {step : ι → ℝ} (grow : Tendsto len l atTop) (even : ∀ᶠ i in l, Even (len i))
    (pos : ∀ i, 0 < step i) (limit : Tendsto step l (𝓝 t)) :
    Tendsto (fun i => hsSquared (transportedLog (evenFlips (len i)) (oddFlips (len i))
      (step i) (pos i).le) / len i) l (𝓝 (layerVariance t)) := by
  have center := (continuous_layerVariance.tendsto t).comp limit
  have lower := center.sub (tendsto_bound grow)
  have upper := center.add (tendsto_bound grow)
  rw [sub_zero] at lower
  rw [add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [even, grow.eventually (eventually_ge_atTop 8)] with i hi big
    dsimp only [Function.comp_apply]
    linarith only [(abs_le.mp (layerVariance_error (pos i) hi big)).1]
  · filter_upwards [even, grow.eventually (eventually_ge_atTop 8)] with i hi big
    exact sub_le_iff_le_add'.mp (abs_le.mp (layerVariance_error (pos i) hi big)).2

end
end Lean4QIntegrability.Blockade
