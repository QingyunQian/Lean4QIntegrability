module

public import Lean4QIntegrability.Core.Blockade.BridgeEquiv
public import Lean4QIntegrability.Core.Blockade.BridgeTraceLimit
import Mathlib.Order.Filter.AtTopBot.Prod

/-! # Uniform comparison of local Hilbert–Schmidt norms on different rings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix Physical Filter Topology

variable {L M m r : ℕ}

/-- A finite ring has the same entrywise norm formula as the limit,
with the exterior completion count as its weight. -/
theorem hsSquared_bridgeRegion (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m) :
    hsSquared (bridgeRegion h i D) =
      ∑ a, ∑ z, bridgeTraceWeight L m a z * ∑ u, ∑ v, Complex.normSq (D a z u v) := by
  rw [hsSquared, ← bridgeRegion_conjTranspose, ← bridgeRegion_mul, normalizedTrace_bridgeRegion]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  change ((bridgeTraceWeight L m a z : ℂ) * ((D a z)ᴴ * D a z).trace).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum]
  rw [Finset.sum_comm]

/-- One threshold works for every pair of lengths and all endpoint pairs. -/
theorem bridgeTraceWeight_compare (m : ℕ) {C : ℝ} (large : 1 < C) :
    ∃ B : ℕ, ∀ L M, B ≤ L → B ≤ M → ∀ a z,
      bridgeTraceWeight M m a z ≤ C * bridgeTraceWeight L m a z := by
  have ev : ∀ᶠ p : ℕ × ℕ in atTop, ∀ a z,
      bridgeTraceWeight p.2 m a z ≤ C * bridgeTraceWeight p.1 m a z := by
    rw [← prod_atTop_atTop_eq]
    refine eventually_all.mpr fun a => eventually_all.mpr fun z => ?_
    have lim := tendsto_bridgeTraceWeight m a z
    exact ((lim.comp tendsto_snd).eventually_lt ((lim.comp tendsto_fst).const_mul C)
      (lt_mul_of_one_lt_left (bridgeLimitWeight_pos _ _ _) large)).mono fun _ h => h.le
  exact eventually_atTop_prod_self.mp ev

/-- The comparison constant can be arbitrarily close to one. The common
threshold does not depend on the matrix, the labels or the location. -/
theorem hsSquared_bridgeRegion_compare (m : ℕ) {C : ℝ} (large : 1 < C) :
    ∃ B : ℕ, ∀ {L M}, B ≤ L → B ≤ M → ∀ (h : m + 2 ≤ L) (k : m + 2 ≤ M)
      (i : Fin L) (j : Fin M) (D : BridgeOperator m),
      hsSquared (bridgeRegion k j D) ≤ C * hsSquared (bridgeRegion h i D) := by
  obtain ⟨B, bound⟩ := bridgeTraceWeight_compare m large
  refine ⟨B, ?_⟩
  intro L M hl hm h k i j D
  rw [hsSquared_bridgeRegion, hsSquared_bridgeRegion, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound L M hl hm a z)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

/-- Specialization to the canonical length-change map between centered regions. -/
theorem hsSquared_centeredBridgeTransfer (r : ℕ) {C : ℝ} (large : 1 < C) :
    ∃ B : ℕ, ∀ {L M}, B ≤ L → B ≤ M → ∀ (h : r + 1 < L / 2) (k : r + 1 < M / 2)
      (Q : centeredBridgeAlgebra L (r + 1)),
      hsSquared (centeredBridgeTransfer h k Q).val ≤ C * hsSquared Q.val := by
  obtain ⟨B, bound⟩ := hsSquared_bridgeRegion_compare (2 * r + 1) large
  refine ⟨B, ?_⟩
  intro L M hl hm h k Q
  obtain ⟨D, rfl⟩ := show ∃ D, centeredBridgeEquiv h D = Q from
    ⟨_, (centeredBridgeEquiv h).apply_symm_apply Q⟩
  rw [centeredBridgeTransfer_apply, centeredBridgeEquiv_apply, centeredBridgeEquiv_apply]
  exact bound hl hm _ _ _ _ D

end Lean4QIntegrability.Blockade
