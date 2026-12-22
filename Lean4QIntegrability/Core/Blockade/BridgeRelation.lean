module

public import Lean4QIntegrability.Core.Blockade.BridgeComparison
public import Lean4QIntegrability.Core.Blockade.BridgeSections
public import Lean4QIntegrability.Core.Quasilocal.SectionTransfer

/-! # Comparing finite-radius local vectors on two periodic rings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Physical Filter

variable {L M r s : ℕ}

/-- Realize the graph of length transfer in the normalized fibers. -/
def bridgeTransferPair (h : r + 1 < L / 2) (k : r + 1 < M / 2) :
    centeredBridgeAlgebra L (r + 1) →ₗ[ℂ] HSFiber L × HSFiber M where
  toFun Q := (hsVector Q.val, hsVector (centeredBridgeTransfer h k Q).val)
  map_add' Q R := by
    rw [map_add]
    exact Prod.ext (hsVector_add _ _) (hsVector_add _ _)
  map_smul' c Q := by
    rw [map_smul]
    exact Prod.ext (hsVector_smul c _) (hsVector_smul c _)

/-- Two vectors represent one operator of radius `r+1`. For insufficient
lengths only the pair of zero vectors is related. -/
def bridgeRelation : SectionRelation HSFiber := fun r L M =>
  if h : r + 1 < L / 2 then
    if k : r + 1 < M / 2 then LinearMap.range (bridgeTransferPair h k) else ⊥
  else ⊥

theorem mem_bridgeRelation (h : r + 1 < L / 2) (k : r + 1 < M / 2)
    {v : HSFiber L} {w : HSFiber M} :
    (v, w) ∈ bridgeRelation r L M ↔ ∃ Q : centeredBridgeAlgebra L (r + 1),
      v = hsVector Q.val ∧ w = hsVector (centeredBridgeTransfer h k Q).val := by
  rw [bridgeRelation, dite_eq_left h, dite_eq_left k, LinearMap.mem_range]
  refine exists_congr fun Q => ?_
  rw [eq_comm]
  exact Prod.ext_iff

theorem bridgeRelation_mono (le : r ≤ s) (h : s + 1 < L / 2) (k : s + 1 < M / 2) :
    bridgeRelation r L M ≤ bridgeRelation s L M := by
  rintro ⟨v, w⟩ rel
  obtain ⟨Q, rfl, rfl⟩ := (mem_bridgeRelation (by omega : r + 1 < L / 2)
    (by omega : r + 1 < M / 2)).mp rel
  refine (mem_bridgeRelation h k).mpr
    ⟨StarSubalgebra.inclusion (centeredBridgeAlgebra_mono L (Nat.succ_le_succ le)) Q,
      rfl, ?_⟩
  rw [centeredBridgeTransfer_mono le]
  rfl

theorem bridgeRelation_compare (r : ℕ) : ∀ᶠ L in evenLengths, ∀ᶠ M in evenLengths,
    ∀ v w, (v, w) ∈ bridgeRelation r L M → ‖w‖ ≤ 2 * ‖v‖ := by
  obtain ⟨B, bound⟩ := hsSquared_centeredBridgeTransfer r (C := 4) (by norm_num)
  have big := (eventually_ge_atTop B).filter_mono evenLengths_le_atTop
  filter_upwards [eventually_room r, big] with L h hL
  filter_upwards [eventually_room r, big] with M k hM v w rel
  obtain ⟨Q, rfl, rfl⟩ := (mem_bridgeRelation h k).mp rel
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_hsVector_sq, norm_hsVector_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact bound hL hM h k Q

theorem mem_bridgeSections_iff_coherent (x : ∀ L, HSFiber L) :
    x ∈ bridgeSections ↔ Coherent evenLengths bridgeRelation x := by
  rw [mem_bridgeSections]
  constructor
  · rintro ⟨r, D, ev⟩
    refine ⟨r, ?_⟩
    filter_upwards [ev] with L hL
    filter_upwards [ev] with M hM
    obtain ⟨h, eqL⟩ := hL
    obtain ⟨k, eqM⟩ := hM
    refine (mem_bridgeRelation h k).mpr ⟨centeredBridgeEquiv h D, eqL, ?_⟩
    rw [centeredBridgeTransfer_apply, eqM]
  rintro ⟨r, hr⟩
  obtain ⟨L, h, ev⟩ := ((eventually_room r).and hr).exists
  obtain ⟨M, k, rel⟩ := ((eventually_room r).and ev).exists
  obtain ⟨Q, eq, _⟩ := (mem_bridgeRelation h k).mp rel
  refine ⟨r, (centeredBridgeEquiv h).symm Q, ?_⟩
  filter_upwards [eventually_room r, ev] with N n rel'
  obtain ⟨R, eq', result⟩ := (mem_bridgeRelation h n).mp rel'
  have same : Q = R := Subtype.ext ((hsVectorEquiv L).injective (eq.symm.trans eq'))
  subst R
  exact ⟨n, result⟩

theorem sectionTransfer_bridge :
    SectionTransfer evenLengths bridgeSections bridgeRelation where
  mono r s le := by
    filter_upwards [eventually_room s] with L h
    filter_upwards [eventually_room s] with M k
    exact bridgeRelation_mono le h k
  compare := bridgeRelation_compare
  mem_iff := mem_bridgeSections_iff_coherent

/-- The threshold for extending a local vector depends only on its radius. -/
theorem hasLocalLifts_bridge :
    HasLocalLifts evenLengths bridgeSections bridgeRelation
      (fun r L x => ∃ X ∈ centeredBridgeAlgebra L (r + 1), hsVector X = x) := by
  intro r
  filter_upwards [eventually_room r] with L h v hv
  obtain ⟨X, hX, rfl⟩ := hv
  let Q : centeredBridgeAlgebra L (r + 1) := ⟨X, hX⟩
  let D := (centeredBridgeEquiv h).symm Q
  refine ⟨bridgeSection D, bridgeSection_mem D, ?_⟩
  filter_upwards [eventually_room r] with M k
  exact (mem_bridgeRelation h k).mpr ⟨Q, rfl, bridgeSection_apply D k⟩

end
end Lean4QIntegrability.Blockade
