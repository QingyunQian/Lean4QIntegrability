module

public import Lean4QIntegrability.Core.Blockade.RingBridge
public import Lean4QIntegrability.Core.Blockade.BridgeTraceLimit
public import Lean4QIntegrability.Core.Blockade.BridgeTranslation
public import Lean4QIntegrability.Core.Blockade.GuardedDensity
public import Lean4QIntegrability.Core.Physical.OperatorNorm
public import Lean4QIntegrability.Core.Quasilocal.SingleRadius

/-! # Quasilocality of compressed translation sums on blockade chains

Padding to an odd interior width and fixing the two boundary sites
places the full translation sum at a single radius. Centering only
changes its scalar part, which converges by the bridge frequencies.
No restriction on the parity of the ring lengths is needed. -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Blockade Matrix Physical Filter Topology
open scoped Matrix.Norms.L2Operator

variable {m k r : ℕ}

private def sectorMean (D : BridgeOperator m) (L : ℕ) : ℂ :=
  ∑ a, ∑ z, (bridgeTraceWeight L m a z : ℂ) * (D a z).trace

private theorem sectorMean_limit (D : BridgeOperator m) :
    Tendsto (sectorMean D) atTop (𝓝 (bridgeTraceLimit D)) :=
  tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun z _ =>
    (tendsto_bridgeTraceWeight m a z).ofReal.mul_const _

private def subtractMean (D : BridgeOperator m) (L : ℕ) : BridgeOperator m :=
  D - sectorMean D L • 1

private theorem centered_sum {L : ℕ} (fit : m + 2 ≤ L) (D : BridgeOperator m) :
    centered (∑ i, bridgeRegion fit i D) = ∑ i, bridgeRegion fit i (subtractMean D L) := by
  have tr : normalizedTrace (∑ i, bridgeRegion fit i D) = (L : ℂ) * sectorMean D L := by
    have add : normalizedTrace (∑ i, bridgeRegion fit i D) =
        ∑ i, normalizedTrace (bridgeRegion fit i D) := by
      simp only [normalizedTrace, trace_sum, Finset.sum_div]
    rw [add]
    simp only [normalizedTrace_bridgeRegion, sectorMean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have piece (i : Fin L) : bridgeRegion fit i (subtractMean D L) =
      bridgeRegion fit i D - sectorMean D L • (1 : Phys .periodic L) := by
    change bridgeRegionHom fit i _ = _
    rw [subtractMean, map_sub, bridgeRegionHom_apply, bridgeRegionHom_apply, bridgeRegion_smul,
      bridgeRegion_one]
  simp only [centered, tr, piece, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

private theorem subtractMean_limit (D : BridgeOperator m) :
    Tendsto (subtractMean D) atTop (𝓝 (D - bridgeTraceLimit D • 1)) :=
  tendsto_const_nhds.sub ((sectorMean_limit D).smul tendsto_const_nhds)

private theorem subtractMean_bound (D : BridgeOperator m) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ, ∀ L, B ≤ L → ‖subtractMean D L‖ ≤ C := by
  let y := D - bridgeTraceLimit D • 1
  refine ⟨‖y‖ + 1, by positivity, ?_⟩
  exact eventually_atTop.mp (((subtractMean_limit D).norm.eventually
    (gt_mem_nhds (lt_add_one ‖y‖))).mono fun _ h => le_of_lt h)

private theorem ql_of_odd_bridgeSum (H : BlockadeFamily .periodic)
    (X : H.toPhysical.OperatorFamily) (D : BridgeOperator (2 * r + 1))
    (agree : ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes) (h : 2 * r + 1 + 2 ≤ L), B ≤ L →
      X L hL = ∑ i, bridgeRegion h i D) : H.toPhysical.QL X := by
  obtain ⟨B, equal⟩ := agree
  obtain ⟨C, hc, M, bound⟩ := subtractMean_bound D
  refine H.toPhysical.ql_of_single_radius X (r + 1)
    (fun L _ => bridgeDensity (subtractMean D L))
    (bridgeDensity (D - bridgeTraceLimit D • 1)) ?_ (max B M)
    (fun L hL _ => H.toPhysical_shiftInvariant L hL) ?_ (sq_pos_of_pos hc) ?_
  · have grow : Tendsto (fun L : H.sizes => L.val) H.toPhysical.lengthFilter atTop :=
      tendsto_comap
    apply tendsto_bridgeDensity (d := fun L : H.sizes => subtractMean D L.val)
    intro a z u v
    exact tendsto_const_nhds.sub (((sectorMean_limit D).comp grow).mul_const
      ((1 : BridgeOperator (2 * r + 1)) a z u v))
  · intro L hL large hr
    change L ∈ H.sizes at hL
    rw [H.embedDensity_bridgeDensity L hL r hr, H.translationAverage_bridgeRegion]
    change (L : ℂ)⁻¹ • centered (X L hL) = _
    rw [equal L hL (by omega) (by omega)]
    exact congrArg (fun Y : Phys .periodic L => (L : ℂ)⁻¹ • Y)
      (centered_sum (by omega : 2 * r + 1 + 2 ≤ L) D)
  intro L hL large hr
  change L ∈ H.sizes at hL
  rw [H.embedDensity_bridgeDensity L hL r hr]
  let i := Chain.offset (⟨0, H.positive L hL⟩ : Fin L) (L - (r + 1))
  have size := (bridgeRegion_norm (by omega : 2 * r + 1 + 2 ≤ L) i
    (subtractMean D L) (by omega)).le.trans (bound L (by omega))
  exact (hsSquared_le_opNorm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) size _)

/-- A compressed sum of all translates of one full-space density is
quasilocal on arbitrary allowed sizes. Only eventual agreement is needed,
including when the density width is zero. -/
theorem ql_of_ringSum (H : BlockadeFamily .periodic)
    (X : H.toPhysical.OperatorFamily) (D : Op (Fin 2) (Fin k))
    (agree : ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes) (h : k ≤ L), B ≤ L →
      X L hL = ringSum h D) : H.toPhysical.QL X := by
  obtain ⟨B, equal⟩ := agree
  -- Use the smallest odd interior wide enough for the original density.
  have pad : k ≤ 2 * (k / 2) + 1 := by omega
  refine ql_of_odd_bridgeSum H X (bridgeRestrict (Op.embed (Fin.castLEEmb pad) D)) ⟨B, ?_⟩
  intro L hL h size
  rw [← ringSum_eq_sum_bridgeRegion, ringSum_pad]
  exact equal L hL _ size

/-- Arbitrary fixed endpoint-sector data give a quasilocal translation
sum, even for an even number of interior sites. -/
theorem ql_of_bridgeSum (H : BlockadeFamily .periodic)
    (X : H.toPhysical.OperatorFamily) (D : BridgeOperator m)
    (agree : ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes) (h : m + 2 ≤ L), B ≤ L →
      X L hL = ∑ i, bridgeRegion h i D) : H.toPhysical.QL X := by
  obtain ⟨B, equal⟩ := agree
  refine H.ql_of_ringSum X (bridgeDensity D) ⟨B, ?_⟩
  intro L hL h size
  rw [equal L hL h size]
  simp only [ringSum, Chain.translationSum, Boundary.starts, map_sum, bridgeRegion]
  rfl

end
end Lean4QIntegrability.BlockadeFamily
