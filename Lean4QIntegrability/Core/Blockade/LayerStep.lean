module

public import Lean4QIntegrability.Core.Blockade.LayerVariance
public import Lean4QIntegrability.Core.Matrix.StepBounds
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Variance density as a function of the step

The positive-step limit along arbitrary growing sequences of even rings
is monotone and locally Lipschitz. At nonpositive arguments the scalar
function is extended by the limiting PXP variance, independently of the
zero-step convention for the matrix logarithm. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open MatrixPath Physical Filter Topology
open scoped goldenRatio

variable {s t : ℝ}

/-- Infinite-volume variance density at a positive step. We extend by
the PXP value for `t ≤ 0`. In particular the value at zero is not the
variance of `transportedLog A B 0 le_rfl`, which is identically zero. -/
def layerVariance (t : ℝ) : ℝ :=
  if ht : 0 < t then
    limUnder atTop (fun n : ℕ => hsSquared
      (transportedLog (evenFlips (n + n)) (oddFlips (n + n)) t ht.le) / (n + n : ℕ))
  else 2 / (2 + φ)

theorem layerVariance_of_nonpos (ht : t ≤ 0) : layerVariance t = 2 / (2 + φ) := by
  rw [layerVariance, dite_eq_right (not_lt.mpr ht)]

theorem evenFlips_hermitian (L : ℕ) : (evenFlips L).IsHermitian := by
  rw [evenFlips, ← Finset.sum_filter]
  exact Tiling.sum_hermitian _

theorem oddFlips_hermitian (L : ℕ) : (oddFlips L).IsHermitian := by
  simpa only [oddFlips, Finset.sum_filter, ite_not] using Tiling.sum_hermitian
    (Finset.univ.filter fun i : Fin L => ¬ Even i.val)

private theorem double_grow : Tendsto (fun n : ℕ => n + n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id

private theorem limit_double (ht : 0 < t) :
    Tendsto (fun n : ℕ => hsSquared
      (transportedLog (evenFlips (n + n)) (oddFlips (n + n)) t ht.le) / (n + n : ℕ))
      atTop (𝓝 (layerVariance t)) := by
  obtain ⟨_, _, _, lim⟩ := exists_transported_flips_limit double_grow
    (Eventually.of_forall fun n => ⟨n, rfl⟩) ht
  rwa [layerVariance, dite_eq_left ht, lim.limUnder_eq]

/-- Every sequence or filter of even lengths tending to infinity gives
the same value. -/
theorem tendsto_layerVariance {ι : Type*} {l : Filter ι} {len : ι → ℕ}
    (grow : Tendsto len l atTop) (even : ∀ᶠ i in l, Even (len i)) (ht : 0 < t) :
    Tendsto (fun i => hsSquared (transportedLog (evenFlips (len i)) (oddFlips (len i))
      t ht.le) / len i) l (𝓝 (layerVariance t)) := by
  have h : Tendsto (fun i => len i / 2) l atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [grow.eventually (eventually_ge_atTop (2 * n))] with i hi
    exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by omega)
  refine ((limit_double ht).comp h).congr' ?_
  filter_upwards [even] with i hi
  obtain ⟨k, hk⟩ := hi
  dsimp only [Function.comp_apply]
  rw [show len i / 2 + len i / 2 = len i by omega]

theorem layerVariance_bounds (t : ℝ) :
    2 / (2 + φ) ≤ layerVariance t ∧ layerVariance t ≤ 4 / (2 + φ) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [layerVariance_of_nonpos ht]
    have pos := Real.goldenRatio_pos
    exact ⟨le_rfl, div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩
  obtain ⟨v, lo, hi, lim⟩ := exists_transported_flips_limit double_grow
    (Eventually.of_forall fun n => ⟨n, rfl⟩) ht
  rw [tendsto_nhds_unique (limit_double ht) lim]
  exact ⟨lo, hi.trans_eq (by ring)⟩

theorem layerVariance_monotone : Monotone layerVariance := by
  intro s t le
  rcases le_or_gt s 0 with hs | hs
  · rw [layerVariance_of_nonpos hs]
    exact (layerVariance_bounds t).1
  refine le_of_tendsto_of_tendsto' (limit_double hs) (limit_double (hs.trans_le le)) fun n => ?_
  exact div_le_div_of_nonneg_right
    (hsSquared_transportedLog_mono (evenFlips_hermitian _) (oddFlips_hermitian _) hs le)
    (Nat.cast_nonneg _)

/-- The Lipschitz coefficient after rescaling by the larger step is
four times the limiting PXP variance per site. -/
theorem max_mul_abs_layerVariance_sub_le (hs : 0 < s) (ht : 0 < t) :
    max s t * |layerVariance s - layerVariance t| ≤
      4 * |s - t| * (2 / (2 + φ)) := by
  apply le_of_tendsto_of_tendsto'
    (((limit_double hs).sub (limit_double ht)).abs.const_mul (max s t))
    ((tendsto_hsSquared_pxp_div.comp double_grow).const_mul (4 * |s - t|))
  intro n
  have bound := abs_hsSquared_transportedLog_sub_le
    (evenFlips_hermitian (n + n)) (oddFlips_hermitian (n + n)) hs ht
  rw [hsSquared_evenFlips_add_oddFlips] at bound
  dsimp only [Function.comp_apply]
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + n)), ← mul_div_assoc,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)

theorem layerVariance_lipschitzOnWith {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith (Real.toNNReal (8 / (2 + φ) / a)) layerVariance (Set.Ici a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hs' : a ≤ s := hs
  have ht' : a ≤ t := ht
  have pos := Real.goldenRatio_pos
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  calc
    _ = a * |layerVariance s - layerVariance t| / a :=
      (mul_div_cancel_left₀ _ ha.ne').symm
    _ ≤ (4 * |s - t| * (2 / (2 + φ))) / a := by
      apply div_le_div_of_nonneg_right _ ha.le
      exact (mul_le_mul_of_nonneg_right (le_max_of_le_left hs') (abs_nonneg _)).trans
        (max_mul_abs_layerVariance_sub_le (ha.trans_le hs') (ha.trans_le ht'))
    _ = _ := by ring

theorem continuousAt_layerVariance_of_pos (ht : 0 < t) : ContinuousAt layerVariance t :=
  (layerVariance_lipschitzOnWith (half_pos ht)).continuousOn.continuousAt
    (Ici_mem_nhds (half_lt_self ht))

end
end Lean4QIntegrability.Blockade
