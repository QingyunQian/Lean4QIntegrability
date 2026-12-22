module

public import Lean4QIntegrability.Core.Blockade.SectionLayers

/-! # Fixed-offset observables and their commutator actions -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Filter Matrix MatrixPath
open scoped Matrix.Norms.L2Operator

variable {L M r : ℕ}

theorem hsLie_hsVector (D X : Phys .periodic L) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (hsLie D) (hsVector X) = hsVector ⁅D, X⁆ :=
  toEuclideanLin_hsVector _ (hsLie_mulVec D X)

/-- Commutation of local data can be carried out in either volume. -/
theorem bridgeRelation_hsLie (h : r + 1 < L / 2) (k : r + 1 < M / 2)
    {D : Phys .periodic L} {E : Phys .periodic M} {v : HSFiber L} {w : HSFiber M}
    (hd : (hsVector D, hsVector E) ∈ bridgeRelation r L M)
    (hx : (v, w) ∈ bridgeRelation r L M) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (hsLie D) v,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (hsLie E) w) ∈ bridgeRelation r L M := by
  obtain ⟨Q, eqD, eqE⟩ := (mem_bridgeRelation h k).mp hd
  obtain ⟨R, rfl, rfl⟩ := (mem_bridgeRelation h k).mp hx
  have left : D = Q.val := (hsVectorEquiv L).injective eqD
  have right : E = (centeredBridgeTransfer h k Q).val := (hsVectorEquiv M).injective eqE
  subst D E
  refine (mem_bridgeRelation h k).mpr ⟨Q * R - R * Q, hsLie_hsVector _ _, ?_⟩
  rw [hsLie_hsVector, map_sub, map_mul, map_mul]
  rfl

theorem preservesSections_hsLie {D : ∀ L, Phys .periodic L}
    (hd : (fun L => hsVector (D L)) ∈ bridgeSections) :
    PreservesSections evenLengths bridgeRelation
      (fun L v => Matrix.toEuclideanCLM (𝕜 := ℂ) (hsLie (D L)) v) := by
  obtain ⟨s, hs⟩ := (sectionTransfer_bridge.mem_iff _).mp hd
  intro r
  refine ⟨max r s, ?_⟩
  filter_upwards [hs, eventually_room (max r s)] with L hl h
  filter_upwards [hl, eventually_room (max r s)] with M hm k v w pair
  exact bridgeRelation_hsLie h k
    (bridgeRelation_mono (le_max_right r s) h k hm)
    (bridgeRelation_mono (le_max_left r s) h k pair)

/-- The position can wrap across the periodic seam, but its coordinate in
one fixed centered region is independent of the total length. -/
theorem mem_bridgeSections_flip_of_site {X : ∀ L, Phys .periodic L} (j : Fin (2 * r + 1))
    (hx : ∀ᶠ L in evenLengths, ∃ h : r + 1 < L / 2, X L = flip .periodic (centeredSite h j)) :
    (fun L => hsVector (X L)) ∈ bridgeSections := by
  refine mem_bridgeSections.mpr ⟨r, fun a z => bridgeFlip a z j, ?_⟩
  filter_upwards [hx] with L hL
  obtain ⟨h, eq⟩ := hL
  exact ⟨h, congrArg hsVector (eq.trans (centeredBridgeFlip_val h j).symm)⟩

theorem mem_bridgeSections_flip_right {X : ∀ L, Phys .periodic L} (d : ℕ)
    (hx : ∀ᶠ L in evenLengths, ∃ h : d < L, X L = flip .periodic ⟨d, h⟩) :
    (fun L => hsVector (X L)) ∈ bridgeSections := by
  apply mem_bridgeSections_flip_of_site (r := d) ⟨d + d, by omega⟩
  filter_upwards [hx, eventually_room d] with L hL h
  obtain ⟨_, eq⟩ := hL
  exact ⟨h, eq.trans (congrArg (flip .periodic) (centeredSite_right h le_rfl).symm)⟩

theorem mem_bridgeSections_flip_left {X : ∀ L, Phys .periodic L} (d : ℕ)
    (hx : ∀ᶠ L in evenLengths, ∃ h : 0 < L,
      X L = flip .periodic (Chain.offset ⟨0, h⟩ (L - d))) :
    (fun L => hsVector (X L)) ∈ bridgeSections := by
  apply mem_bridgeSections_flip_of_site (r := d) ⟨d - d, by omega⟩
  filter_upwards [hx, eventually_room d] with L hL h
  obtain ⟨_, eq⟩ := hL
  exact ⟨h, eq.trans (congrArg (flip .periodic) (centeredSite_left h le_rfl).symm)⟩

end Lean4QIntegrability.Blockade
