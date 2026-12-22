module

public import Lean4QIntegrability.Core.Blockade.BridgeComparison
public import Lean4QIntegrability.Core.Blockade.BridgeSections
public import Lean4QIntegrability.Core.Blockade.BridgeTests
public import Lean4QIntegrability.Core.Quasilocal.LocalProjections

/-! # Finite-radius projections for normalized Hilbert–Schmidt sections -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Physical Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {L r : ℕ}

/-- Index zero projects onto the first nonscalar centered region. -/
def bridgeProjection (r L : ℕ) : HSFiber L →L[ℂ] HSFiber L :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (hproj (centeredBridgeSpace L (r + 1)))

theorem bridgeProjection_contract (r L : ℕ) (v : HSFiber L) :
    ‖bridgeProjection r L v‖ ≤ ‖v‖ := by
  change ‖(hproj (centeredBridgeSpace L (r + 1))).toEuclideanLin v‖ ≤ ‖v‖
  rw [hproj, LinearEquiv.apply_symm_apply]
  exact Submodule.norm_starProjection_apply_le _ v

theorem bridgeProjection_apply (r : ℕ) (X : Phys .periodic L) :
    bridgeProjection r L (hsVector X) =
      hsVector (hprojMatrix (centeredBridgeSpace L (r + 1)) X) :=
  toEuclideanLin_hsVector _ (hprojMatrix_vec (centeredBridgeSpace L (r + 1)) X).symm

theorem bridgeProjection_fixed {X : Phys .periodic L}
    (hX : X ∈ centeredBridgeAlgebra L (r + 1)) :
    bridgeProjection r L (hsVector X) = hsVector X :=
  toEuclideanLin_hsVector _ ((hproj_fixed_iff (centeredBridgeSpace L (r + 1)) _).mpr hX)

/-- Entrywise convergence on one finite interval gives norm convergence of
the associated sections, although their ambient dimensions vary. -/
theorem tendsto_norm_bridgeSection_sub
    {d : ℕ → BridgeOperator (2 * r + 1)} {D : BridgeOperator (2 * r + 1)}
    (hd : ∀ a z u v, Tendsto (fun L => d L a z u v) evenLengths (𝓝 (D a z u v))) :
    Tendsto (fun L => ‖bridgeSection (d L) L - bridgeSection D L‖) evenLengths (𝓝 0) := by
  have h : Tendsto (fun L => ∑ a, ∑ z, bridgeTraceWeight L (2 * r + 1) a z *
      ∑ u, ∑ v, Complex.normSq (d L a z u v - D a z u v)) evenLengths (𝓝 0) := by
    have eq : (0 : ℝ) = ∑ a, ∑ z, bridgeLimitWeight (2 * r + 1) a z *
        ∑ u, ∑ v, Complex.normSq (D a z u v - D a z u v) := by simp
    rw [eq]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun z _ =>
      ((tendsto_bridgeTraceWeight (2 * r + 1) a z).mono_left evenLengths_le_atTop).mul ?_
    exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      (Complex.continuous_normSq.tendsto _).comp ((hd a z u v).sub_const _)
  have h' := h.sqrt
  rw [Real.sqrt_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_room r] with L hL
  rw [bridgeSection_apply (d L) hL, bridgeSection_apply D hL, ← hsVector_sub,
    ← Real.sqrt_sq (norm_nonneg _), norm_hsVector_sq,
    ← show (centeredBridgeEquiv hL (d L - D)).val =
      (centeredBridgeEquiv hL (d L)).val - (centeredBridgeEquiv hL D).val by
        rw [map_sub]; rfl,
    centeredBridgeEquiv_apply, hsSquared_bridgeRegion]
  rfl

theorem approximable_bridgeProjection {x : ∀ L, HSFiber L}
    (tests : PairingLimits evenLengths bridgeSections x) (r : ℕ) :
    Approximable evenLengths bridgeSections (fun L => bridgeProjection r L (x L)) := by
  let X (L : ℕ) := (hsVectorEquiv L).symm (x L)
  have repr (L : ℕ) : hsVector (X L) = x L := (hsVectorEquiv L).apply_symm_apply _
  have lim (D : BridgeOperator (2 * r + 1)) :
      ∃ z, Tendsto (fun L => centeredTest D (X L)) evenLengths (𝓝 z) := by
    obtain ⟨z, hz⟩ := tests _ (bridgeSection_mem D)
    refine ⟨z, hz.congr' ?_⟩
    filter_upwards [eventually_room r] with L h
    rw [centeredTest, dite_eq_left h, bridgeSection_apply D h, ← repr L, inner_hsVector]
  obtain ⟨D, hd⟩ := tendsto_centeredCoordinates (length := id)
    (tendsto_id.mono_left evenLengths_le_atTop) X lim
  have hz := tendsto_norm_bridgeSection_sub (d := fun L => projectedData r (X L)) hd
  intro ε hε
  refine ⟨bridgeSection D, bridgeSection_mem D, ?_⟩
  filter_upwards [eventually_room r, hz.eventually (gt_mem_nhds hε)] with L h small
  rw [bridgeSection_apply _ h, projectedData, dite_eq_left h, centeredCoordinates_val] at small
  rw [← repr L, bridgeProjection_apply]
  exact small

theorem localProjections_bridge :
    LocalProjections evenLengths bridgeSections bridgeProjection where
  contract := bridgeProjection_contract
  fixed y hy := by
    obtain ⟨r, D, hr⟩ := mem_bridgeSections.mp hy
    filter_upwards [tendsto_fst.eventually hr, tendsto_snd.eventually (eventually_ge_atTop r)]
      with z hz large
    obtain ⟨h, eq⟩ := hz
    rw [eq]
    exact bridgeProjection_fixed
      (centeredBridgeAlgebra_mono z.1 (Nat.succ_le_succ large) (centeredBridgeEquiv h D).property)
  recover _ tests r := approximable_bridgeProjection tests r

end
end Lean4QIntegrability.Blockade
