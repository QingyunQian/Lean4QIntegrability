module

public import Lean4QIntegrability.Core.Blockade.SplitGenerator
public import Lean4QIntegrability.Core.Matrix.BandTruncation

/-! # Uniform tails of compressed split generators

Inside a fixed compression, the input label in the sitewise decay
estimate is bounded independently of the length. Indexing the remaining
sites by their distance beyond the cutoff gives a geometric tail. -/

namespace Lean4QIntegrability.Blockade

open Filter MatrixPath
open scoped Matrix.Norms.L2Operator Topology

variable {L : ℕ} {t a B : ℝ}

private theorem sum_cutoff_tail {α : Type*} [Fintype α] {d : α → ℕ}
    {f : α → ℝ} {M k N : ℕ} {C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (cover : ∀ r, (Finset.univ.filter fun x => d x = r).card ≤ M) (hk : k ≤ N)
    (decay : ∀ x, f x ≤ Real.exp (-a * ((d x : ℝ) - k)) * C) (r : ℕ) :
    ∑ x with r < d x, f x ≤
      (1 - Real.exp (-a))⁻¹ * (M * (Real.exp (-a * r) * (Real.exp (a * N) * C))) := by
  let s := Finset.univ.filter fun x => r < d x
  let D := Real.exp (-a * r) * (Real.exp (a * N) * C)
  have hD : 0 ≤ D := by unfold D; positivity
  have count (u : ℕ) : (s.filter fun x => d x - r = u).card ≤ M := by
    refine (Finset.card_le_card ?_).trans (cover (u + r))
    intro x hx
    obtain ⟨xs, xd⟩ := Finset.mem_filter.mp hx
    have xr := (Finset.mem_filter.mp xs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have cut (x : α) (hx : x ∈ s) :
      f x ≤ Real.exp (-a * (((d x - r : ℕ) : ℝ) - (0 : ℕ))) * D := by
    refine (decay x).trans ?_
    have dr := (Finset.mem_filter.mp hx).2.le
    unfold D
    rw [Nat.cast_sub dr, Nat.cast_zero, sub_zero, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ hC
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk : (k : ℝ) ≤ N) ha.le]
  have block (x : α) (hx : x ∈ s) : f x ≤ Real.exp (-a * (0 : ℕ)) * D := by
    apply (cut x hx).trans
    apply mul_le_mul_of_nonneg_right _ hD
    apply Real.exp_le_exp.mpr
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity)
  simpa only [Nat.cast_zero, mul_zero, zero_add, sub_zero, Real.exp_zero, one_mul, D, s]
    using sum_le_of_two_decays (d := fun x => d x - r) count ha hD 0 0 block cut

/-- A length-independent estimate on the contribution from sites
whose cutoff exceeds `r`. The radius `N` may include every block. -/
public theorem split_generator_tail_le (even : Even L) (bound : |t| ≤ B) (ha : 0 < a)
    (small : bandError 2 (Real.exp (48 * B)) a ≤ 1 / 2) (N r : ℕ) :
    ‖bandTruncation (centeredBridgeBlocks L) N
      (∑ j : Fin L with r < splitCutoff j,
        polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (hsSplitTerm L t j))‖ ≤
      (2 * (N : ℝ) + 1) * ((1 - Real.exp (-a))⁻¹ *
        (3 * (Real.exp (-a * r) * (Real.exp (a * N) * (9 * Real.exp (2 * B)))))) := by
  have hP := centeredBridgeBlocks_resolution L
  have hg := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  apply (hP.banded_bandTruncation N _).norm_le hP (by positivity)
  intro i k
  rw [hP.block_bandTruncation]
  split
  · rename_i inside
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    exact sum_cutoff_tail ha (by positivity) (splitCutoff_card L) inside.2
      (fun j => polarTerm_cutoff_decay hP (split_bandSimilarity even bound) ha.le small
        ((hsSplitTerm_left_control even t j).blockDirection bound)
        ((hsSplitTerm_right_control even t j).blockDirection bound) i k) r
  rw [norm_zero]
  positivity

/-- A single site radius works for all even lengths and all steps
in a bounded interval, for each fixed compression. -/
public theorem eventually_split_generator_tail (B : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ {L : ℕ}, Even L → ∀ {t : ℝ}, |t| ≤ B →
      ‖bandTruncation (centeredBridgeBlocks L) N
        (∑ j : Fin L with r < splitCutoff j,
          polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (hsSplitTerm L t j))‖ < ε := by
  obtain ⟨a, ha, small⟩ := exists_bandError_radius 2 (Real.exp (48 * B))
  have le := small a (abs_of_pos ha).le
  have ht : bandError 2 (Real.exp (48 * B)) a ≤ 1 / 2 := by
    nlinarith [bandError_nonneg 2 (Real.exp_pos (48 * B)).le a]
  have tail : Tendsto (fun r : ℕ => Real.exp (-a * r)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have lim := ((tail.mul_const (Real.exp (a * N) * (9 * Real.exp (2 * B)))).const_mul
    (3 : ℝ)).const_mul ((1 - Real.exp (-a))⁻¹)
  have total := lim.const_mul (2 * (N : ℝ) + 1)
  simp only [zero_mul, mul_zero] at total
  filter_upwards [total.eventually_lt_const hε] with r hr L even t bound
  exact (split_generator_tail_le even bound ha ht N r).trans_lt hr

public theorem exists_split_generator_tail (t : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ {L : ℕ}, Even L →
      ‖bandTruncation (centeredBridgeBlocks L) N
        (∑ j : Fin L with r < splitCutoff j,
          polarTerm (hsAd (splitProduct (evenFlips L) (oddFlips L) t)) (hsSplitTerm L t j))‖ < ε := by
  obtain ⟨r, hr⟩ := (eventually_split_generator_tail |t| N hε).exists
  exact ⟨r, fun {_} even => hr even le_rfl⟩

end Lean4QIntegrability.Blockade
