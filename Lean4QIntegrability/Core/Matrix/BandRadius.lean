module

public import Lean4QIntegrability.Core.Matrix.BandRelative
import Mathlib.Tactic.NormNum

/-! # A uniform interval of small exponential weights -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Topology

/-- The relative error is small on an interval depending only on the bandwidth and
the block bound. The closed interval includes both choices of sign. -/
theorem exists_bandError_radius (b : ℕ) (K : ℝ) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| ≤ ε →
      2 * bandError b K t + bandError b K t ^ 2 ≤ 1 / 2 := by
  let f (t : ℝ) := 2 * bandError b K t + bandError b K t ^ 2
  have cont : ContinuousAt f 0 := by unfold f bandError; fun_prop
  have zero : f 0 = 0 := by simp [f, bandError]
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ 1 / 2 :=
    (cont.eventually (gt_mem_nhds (show f 0 < 1 / 2 by rw [zero]; norm_num))).mono
      fun _ ht => le_of_lt ht
  obtain ⟨ε, pos, bound⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp small
  refine ⟨ε, pos, fun t ht => bound ?_⟩
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht

theorem bandError_nonneg (b : ℕ) {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    0 ≤ bandError b K t := by
  apply mul_nonneg (mul_nonneg (sq_nonneg _) hK)
  exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))

end
end Lean4QIntegrability.MatrixPath
