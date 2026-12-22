module

public import Lean4QIntegrability.Core.Blockade.TiledVariance
import Lean4QIntegrability.Core.Blockade.BlockVarianceError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverse-length rate from a one-sided estimate for deleting flips

The bound assumes the loss in the squared norm is nonnegative and at most
four per omitted site. For two complete blocks, the finite-size correction
costs at most one block density per block. Keeping the sign of the omitted
tail in both comparisons gives a uniform error of at most `16 / L`. -/

@[expose] public section

open Filter Topology
open scoped goldenRatio

namespace Lean4QIntegrability.Blockade.Tiling
noncomputable section

variable {L m : ℕ} {t v : ℝ} {f : ℕ → ℝ}

/-- Variance per site of the ring retaining all complete blocks of
`m` active sites, with one missing site per interval of length `m+1`. -/
def blockDensity (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (L : ℕ) :=
  (↑(L / (m + 1)) : ℝ) / L * blockVariance (evenSites m) (oddSites m) t ht L

/-- Four times the fraction of sites omitted, including the incomplete tail. -/
def densityError (m L : ℕ) :=
  4 * ((↑(L / (m + 1)) : ℝ) + ↑(L % (m + 1))) / L

private theorem tendsto_blockDensity (m : ℕ) (ht : 0 ≤ t) :
    Tendsto (blockDensity m t ht) atTop
      (𝓝 (blockVarianceLimit (evenSites m) (oddSites m) t ht / ((m : ℝ) + 1))) := by
  have lim := (tendsto_blockNorm m t ht).pow 2
  have hp := blockVarianceLimit_nonneg (evenSites m) (oddSites m) t ht
  rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, one_mul] at lim
  refine lim.congr fun L => ?_
  have h := blockVariance_nonneg (evenSites m) (oddSites m) t ht L
  exact Real.sq_sqrt (show 0 ≤ blockDensity m t ht L by unfold blockDensity; positivity)

private theorem tendsto_densityError (m : ℕ) :
    Tendsto (densityError m) atTop (𝓝 (4 / ((m : ℝ) + 1))) := by
  have lim := (tendsto_errorBound m).pow 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc] at lim
  norm_num at lim
  refine lim.congr fun L => ?_
  rw [errorBound, densityError, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
  norm_num

private theorem fixed_density_loss (ht : 0 ≤ t) (hm : Even (m + 1))
    (lim : Tendsto (fun n : ℕ => f (n + n)) atTop (𝓝 v))
    (cut : ∀ {L : ℕ}, m + 2 ≤ L → Even L → Even (m + 1) →
      0 ≤ f L - blockDensity m t ht L ∧ f L - blockDensity m t ht L ≤ densityError m L) :
    0 ≤ v - blockVarianceLimit (evenSites m) (oddSites m) t ht / ((m : ℝ) + 1) ∧
      v - blockVarianceLimit (evenSites m) (oddSites m) t ht / ((m : ℝ) + 1) ≤
        4 / ((m : ℝ) + 1) := by
  have grow : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have loss := lim.sub ((tendsto_blockDensity m ht).comp grow)
  have bounds : ∀ᶠ n : ℕ in atTop, 0 ≤ f (n + n) - blockDensity m t ht (n + n) ∧
      f (n + n) - blockDensity m t ht (n + n) ≤ densityError m (n + n) := by
    filter_upwards [eventually_ge_atTop (m + 2)] with n hn
    exact cut (by omega) ⟨n, rfl⟩ hm
  exact ⟨ge_of_tendsto loss (bounds.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto loss ((tendsto_densityError m).comp grow)
      (bounds.mono fun _ h => h.2)⟩

private theorem two_blocks_error (ht : 0 ≤ t) (hd : 4 ≤ m + 1) (fit : 2 * (m + 1) ≤ L) :
    |blockVariance (evenSites m) (oddSites m) t ht L -
      blockVarianceLimit (evenSites m) (oddSites m) t ht| ≤
        blockVarianceLimit (evenSites m) (oddSites m) t ht / ((m : ℝ) + 1) := by
  have bound (n : ℕ) (hn : 3 ≤ n) : 2 * (n + 1) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have cmp : 2 * |ψ / φ| ^ (L - (m + 2)) ≤ 1 / ((m : ℝ) + 1) := by
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) abs_goldenConj_div_lt_half.le _) (by norm_num)).trans
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have power := bound (L - (m + 2)) (by omega)
    exact_mod_cast (show 2 * (m + 1) ≤ 2 ^ (L - (m + 2)) by omega)
  apply (blockVariance_error _ _ _ _ (by omega)).trans
  exact (mul_le_mul_of_nonneg_right cmp
    (blockVarianceLimit_nonneg _ _ _ _)).trans_eq (by rw [div_mul_eq_mul_div, one_mul])

private theorem density_estimate {N D r x y B W : ℝ}
    (pos : 0 < N) (hd : 0 < D) (size : N = 2 * D + r) (hr : r ≤ 2)
    (upper : v ≤ 2) (density : y = W / D)
    (near : |B - W| ≤ y) (loss : 0 ≤ v - y ∧ v - y ≤ 4 / D)
    (cut : 0 ≤ x - 2 / N * B ∧ x - 2 / N * B ≤ 4 * (2 + r) / N) :
    |x - v| ≤ 16 / N := by
  have eq := (eq_div_iff hd.ne').mp density
  obtain ⟨close₁, close₂⟩ := abs_le.mp near
  obtain ⟨lo, hi⟩ := loss
  rw [le_div_iff₀ hd] at hi
  obtain ⟨left, right⟩ := cut
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ pos] at left
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne'] at right
  have scale : (x - v) * N = x * N - 2 * W - 2 * D * (v - y) - r * v := by
    rw [← eq, size]
    ring
  rw [le_div_iff₀ pos, ← abs_of_pos pos, ← abs_mul, scale, abs_le]
  -- The lower error costs at most 2D(v−y) + (r+2)v.
  -- The upper error costs at most 8 + 4r + (2−r)y.
  constructor
  · nlinarith only [left, close₁, lo, hi, upper,
      mul_le_mul_of_nonneg_right hr (show 0 ≤ v by linarith)]
  · nlinarith only [right, close₂, lo, upper, mul_nonneg hd.le lo,
      mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2 - v by linarith), hr]

/-- Given an even-size limit at most two and a one-sided deletion
estimate, the variance density has a uniform inverse-length error.
The hypothesis charges at most four for each removed site before
normalization by the full length. -/
theorem density_rate (ht : 0 ≤ t)
    (lim : Tendsto (fun n : ℕ => f (n + n)) atTop (𝓝 v)) (upper : v ≤ 2)
    (cut : ∀ {m L : ℕ}, m + 2 ≤ L → Even L → Even (m + 1) →
      0 ≤ f L - blockDensity m t ht L ∧ f L - blockDensity m t ht L ≤ densityError m L)
    (even : Even L) (large : 8 ≤ L) :
    |f L - v| ≤ 16 / L := by
  let m := 2 * (L / 4) - 1
  have hm : Even (m + 1) := ⟨L / 4, by unfold m; omega⟩
  have hd : 4 ≤ m + 1 := by unfold m; omega
  have two : 2 * (m + 1) ≤ L := by unfold m; omega
  have rest : L ≤ 2 * (m + 1) + 2 := by
    obtain ⟨n, eq⟩ := even
    unfold m
    omega
  have blocks : L / (m + 1) = 2 := Nat.div_eq_of_lt_le two (by omega)
  have sum := Nat.mod_add_div L (m + 1)
  rw [blocks] at sum
  have size : (L : ℝ) = 2 * ((m : ℝ) + 1) + ↑(L % (m + 1)) := by
    exact_mod_cast (show L = 2 * (m + 1) + L % (m + 1) by omega)
  have rem : (↑(L % (m + 1)) : ℝ) ≤ 2 := by
    exact_mod_cast (show L % (m + 1) ≤ 2 by omega)
  have loss := fixed_density_loss ht hm lim cut
  have bound := cut (m := m) (by omega) even hm
  rw [blockDensity, densityError, blocks, Nat.cast_ofNat] at bound
  exact density_estimate (by positivity) (by positivity) size rem upper rfl
    (two_blocks_error ht hd two) loss bound

end
end Lean4QIntegrability.Blockade.Tiling
