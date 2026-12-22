module

public import Lean4QIntegrability.Core.Blockade.BridgeProbeEstimate
public import Lean4QIntegrability.Core.Blockade.BridgeComparison
public import Lean4QIntegrability.Core.Blockade.BridgeFaithful
import Mathlib.Tactic.Ring

/-! # Strictly positive variance density for a nonscalar bridge sum

A single nonscalar translation sum on a ring large enough for the
probe identity gives a nonzero sector commutator. Faithfulness of
the limiting trace then gives a positive lower bound on the variance
per site, uniformly for all sufficiently long rings. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix Physical Filter Topology

variable {m : ℕ}

/-- A nonzero fixed density has a uniformly positive squared norm in
every sufficiently large window. A second fixed density admits a
simultaneous upper bound, even if it vanishes. -/
theorem bridgeRegion_hsSquared_bounds {Y : BridgeOperator m} (nz : Y ≠ 0)
    (Z : BridgeOperator m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ B : ℕ, ∀ L, B ≤ L →
      ∀ (h : m + 2 ≤ L) (i : Fin L),
      a ≤ hsSquared (bridgeRegion h i Y) ∧ hsSquared (bridgeRegion h i Z) ≤ b := by
  let f (W : BridgeOperator m) (L : ℕ) :=
    ∑ a, ∑ z, bridgeTraceWeight L m a z * ∑ u, ∑ v, Complex.normSq (W a z u v)
  let v (W : BridgeOperator m) := (bridgeTraceLimit (star W * W)).re
  have lim (W : BridgeOperator m) : Tendsto (f W) atTop (𝓝 (v W)) := by
    rw [show v W = _ from bridgeTraceLimit_square W]
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun z _ =>
      (tendsto_bridgeTraceWeight m a z).mul_const _
  have pos : 0 < v Y := bridgeTraceLimit_pos nz
  have nonneg : 0 ≤ v Z := bridgeTraceLimit_nonneg Z
  refine ⟨v Y / 2, v Z + 1, by positivity, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [(lim Y).eventually (lt_mem_nhds (half_lt_self pos)),
    (lim Z).eventually (gt_mem_nhds (lt_add_one (v Z)))] with L lo hi h i
  rw [hsSquared_bridgeRegion, hsSquared_bridgeRegion]
  exact ⟨le_of_lt lo, le_of_lt hi⟩

private theorem packing_bound {L d : ℕ} (pd : 0 < d) (lt : d ≤ L) :
    (L : ℝ) ≤ 2 * d * ((L / d : ℕ) : ℝ) := by
  have lo := Nat.div_pos lt pd
  have bound : d ≤ d * (L / d) := by
    simpa using Nat.mul_le_mul_left d lo
  have rest := Nat.mod_lt L pd
  have decomp := Nat.mod_add_div L d
  have nat : L ≤ 2 * d * (L / d) := by rw [Nat.mul_assoc]; omega
  exact_mod_cast nat

private theorem lower_of_packing {L d : ℕ} (pd : 0 < d) (lt : d ≤ L)
    {a b x : ℝ} (pb : 0 < b) (est : ((L / d : ℕ) : ℝ) * a ^ 2 ≤ b * x) :
    a ^ 2 / (2 * d * b) ≤ x / L := by
  have pl : (0 : ℝ) < L := by exact_mod_cast pd.trans_le lt
  have dd : (0 : ℝ) < d := by exact_mod_cast pd
  rw [div_le_div_iff₀ (by positivity) pl]
  calc
    _ ≤ a ^ 2 * (2 * d * ((L / d : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (packing_bound pd lt) (sq_nonneg a)
    _ = 2 * d * (((L / d : ℕ) : ℝ) * a ^ 2) := by ring
    _ ≤ 2 * d * (b * x) := mul_le_mul_of_nonneg_left est (by positivity)
    _ = _ := by ring

/-- One nonscalar ring suffices, even if the guarded window fills it
exactly. No self-adjointness or trace normalization of `D` is assumed. -/
theorem exists_bridgeSum_variance_lower (D : BridgeOperator m) {L : ℕ}
    (large : 2 * m + 5 ≤ L)
    (nonScalar : ¬∃ z : ℂ,
      (∑ i : Fin L, bridgeRegion (by omega : m + 2 ≤ L) i D) = z • 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ N (h : m + 2 ≤ N), B ≤ N →
      c ≤ hsSquared (centered (∑ i : Fin N, bridgeRegion h i D)) / N := by
  obtain ⟨A, nz⟩ := not_forall.mp (mt (bridgeSum_scalar_of_probe D large) nonScalar)
  obtain ⟨a, b, pa, pb, B, bound⟩ := bridgeRegion_hsSquared_bounds nz
    ⁅star (bridgeProbe m A), ⁅bridgeProbe m A, bridgePanel D⁆⁆
  refine ⟨a ^ 2 / (2 * ((2 * m + 6 : ℕ) : ℝ) * b), by positivity, max B (2 * m + 6), ?_⟩
  intro N h size
  obtain ⟨le, fit⟩ := max_le_iff.mp size
  exact lower_of_packing (by omega) fit pb (hsSquared_bridgeSum_lower A D fit pa.le
    (fun i => (bound N le (by omega) i).1) (fun i => (bound N le (by omega) i).2))

end
end Lean4QIntegrability.Blockade
