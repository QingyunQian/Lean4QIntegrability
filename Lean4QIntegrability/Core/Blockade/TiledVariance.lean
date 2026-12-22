module

public import Lean4QIntegrability.Core.Blockade.LayerCut
public import Lean4QIntegrability.Core.Blockade.BlockTrace
public import Lean4QIntegrability.Core.Blockade.BlockVariance

/-! # Variance of a tiled ring and its approximation error -/

@[expose] public section

namespace Lean4QIntegrability.Blockade.Tiling
noncomputable section

open MatrixPath Physical Filter Topology

variable {L m : ℕ} {t : ℝ}

def evenSites (m : ℕ) : Finset (Fin m) := Finset.univ.filter fun r => Even (r.val + 1)

def oddSites (m : ℕ) : Finset (Fin m) := Finset.univ.filter fun r => ¬ Even (r.val + 1)

/-- Each complete block has exactly the same physical second moment
on the ring. Separation kills all cross terms. -/
theorem hsSquared_tiled (e o : Finset (Fin m)) (length : m + 2 ≤ L) (ht : 0 ≤ t) :
    hsSquared (transportedLog (∑ p ∈ sites L e, flip .periodic p)
      (∑ p ∈ sites L o, flip .periodic p) t ht) =
      (↑(L / (m + 1)) : ℝ) * blockVariance e o t ht L := by
  rw [sum_sites, sum_sites, hsSquared_transportedLog_sum _ _ _
    (fun _ _ _ _ ne _ hp _ hq => separate_sites ne e o hp hq)]
  simp only [sum_site, hsSquared_transportedLog_block e o t ht length, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem layerNorm_tiled (length : m + 2 ≤ L) (hm : Even (m + 1)) (ht : 0 ≤ t) :
    layerNorm (sites L (Finset.univ : Finset (Fin m))) t ht =
      Real.sqrt ((↑(L / (m + 1)) : ℝ) * blockVariance (evenSites m) (oddSites m) t ht L) := by
  unfold layerNorm evenSites oddSites
  rw [filter_sites hm L Even (fun _ _ h => h),
    filter_sites hm L (fun a => ¬ Even a) (fun _ _ h => not_congr h),
    hsSquared_tiled _ _ length]

/-- Physical root mean square, scaled by the square root of the length. -/
def fullNorm (t : ℝ) (ht : 0 ≤ t) (L : ℕ) :=
  Real.sqrt (hsSquared (transportedLog (evenFlips L) (oddFlips L) t ht) / L)

def blockNorm (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (L : ℕ) :=
  Real.sqrt ((↑(L / (m + 1)) : ℝ) / L * blockVariance (evenSites m) (oddSites m) t ht L)

def errorBound (m L : ℕ) :=
  2 * Real.sqrt (((↑(L / (m + 1)) : ℝ) + ↑(L % (m + 1))) / L)

/-- The block approximation leaves one site inactive per interval
and omits every flip in the final incomplete interval. -/
theorem norm_error (length : m + 2 ≤ L) (hL : Even L) (hm : Even (m + 1)) (ht : 0 < t) :
    |fullNorm t ht.le L - blockNorm m t ht.le L| ≤ errorBound m L := by
  have h := layerNorm_sub_le hL (sites L (Finset.univ : Finset (Fin m))) t ht
  rw [layerNorm_univ, layerNorm_tiled length hm, missing_card, Nat.cast_add] at h
  unfold fullNorm blockNorm errorBound
  have pos := blockVariance_nonneg (evenSites m) (oddSites m) t ht.le L
  rw [div_mul_eq_mul_div, Real.sqrt_div (hsSquared_nonneg _), Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity), ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

private theorem remainder_limit (m : ℕ) :
    Tendsto (fun L : ℕ => (↑(L % (m + 1)) : ℝ) / L) atTop (𝓝 0) := by
  have const : Tendsto (fun _ : ℕ => (m : ℝ)) atTop (𝓝 m) := tendsto_const_nhds
  refine squeeze_zero' (Eventually.of_forall fun L => by positivity) ?_
    (const.div_atTop tendsto_natCast_atTop_atTop)
  refine Eventually.of_forall fun L => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt L (Nat.succ_pos m))

private theorem count_limit (m : ℕ) :
    Tendsto (fun L : ℕ => (↑(L / (m + 1)) : ℝ) / L) atTop (𝓝 (1 / ((m : ℝ) + 1))) := by
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (one.sub (remainder_limit m)).div_const ((m : ℝ) + 1)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have pos : 0 < (L : ℝ) := by positivity
  have eq : (↑(L % (m + 1)) : ℝ) + ((m : ℝ) + 1) * ↑(L / (m + 1)) = ↑L := by
    exact_mod_cast Nat.mod_add_div L (m + 1)
  field_simp
  nlinarith

theorem tendsto_errorBound (m : ℕ) :
    Tendsto (errorBound m) atTop (𝓝 (2 * Real.sqrt (1 / ((m : ℝ) + 1)))) := by
  have h := ((count_limit m).add (remainder_limit m)).sqrt.const_mul 2
  rw [add_zero] at h
  exact h.congr fun _ => by rw [errorBound, add_div]

theorem tendsto_blockNorm (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (blockNorm m t ht) atTop
      (𝓝 (Real.sqrt (1 / ((m : ℝ) + 1) *
        blockVarianceLimit (evenSites m) (oddSites m) t ht))) :=
  ((count_limit m).mul (tendsto_blockVariance _ _ _ _)).sqrt

private theorem small_error {ε : ℝ} (pos : 0 < ε) :
    ∃ m : ℕ, Even (m + 1) ∧ 2 * Real.sqrt (1 / ((m : ℝ) + 1)) < ε := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.const_mul 2
  rw [Real.sqrt_zero, mul_zero] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds pos))
  exact ⟨N + N + 1, ⟨N + 1, by omega⟩, hN _ (by omega)⟩

private theorem eventually_near {ε : ℝ} (ht : 0 < t) (pos : 0 < ε) :
    ∃ y : ℝ, ∀ᶠ L in atTop, Even L → |fullNorm t ht.le L - y| < ε := by
  obtain ⟨m, hm, small⟩ := small_error (half_pos pos)
  let y := Real.sqrt (1 / ((m : ℝ) + 1) * blockVarianceLimit (evenSites m) (oddSites m) t ht.le)
  refine ⟨y, ?_⟩
  filter_upwards [eventually_ge_atTop (m + 2), (tendsto_errorBound m).eventually (gt_mem_nhds small),
    (Metric.tendsto_nhds.mp (tendsto_blockNorm m t ht.le)) (ε / 2) (half_pos pos)] with L hl he hb
  intro even
  have h₁ := (norm_error hl even hm ht).trans_lt he
  rw [Real.dist_eq] at hb
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₁ hb).trans_eq (add_halves ε))

/-- A single limiting norm for all even rings. -/
theorem exists_norm_limit (ht : 0 < t) :
    ∃ x : ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L in atTop, Even L → |fullNorm t ht.le L - x| < ε := by
  let f := fun n : ℕ => fullNorm t ht.le (n + n)
  have cauchy : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε pos
    obtain ⟨y, near⟩ := eventually_near ht (half_pos pos)
    obtain ⟨N, hN⟩ := eventually_atTop.1 near
    refine ⟨N, fun i hi j hj => ?_⟩
    have a := hN (i + i) (by omega) ⟨i, rfl⟩
    have b := hN (j + j) (by omega) ⟨j, rfl⟩
    rw [Real.dist_eq]
    exact (abs_sub_le (f i) y (f j)).trans_lt
      ((add_lt_add a ((abs_sub_comm y _).trans_lt b)).trans_eq (add_halves ε))
  obtain ⟨x, lim⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨x, fun ε pos => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp lim ε pos)
  filter_upwards [eventually_ge_atTop (N + N)] with L hL
  rintro ⟨n, rfl⟩
  exact (Real.dist_eq _ _).symm.trans_lt (hN n (by omega))

end
end Lean4QIntegrability.Blockade.Tiling
