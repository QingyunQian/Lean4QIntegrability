module

public import Lean4QIntegrability.Core.Blockade.BridgeRelation
public import Lean4QIntegrability.Core.Blockade.BridgeSupport
public import Lean4QIntegrability.Core.Matrix.SignApprox

/-! # The centered block resolution is adapted to common local sections -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open MatrixPath Filter

/-- Every common section has eventually finite support in radius, and
each tapered vector can be lifted uniformly in the ring length. -/
theorem sectionBands_bridge :
    SectionBands evenLengths bridgeSections bridgeRelation bridgeLocal centeredBridgeBlocks where
  transfer := sectionTransfer_bridge
  lifts := hasLocalLifts_bridge
  resolution := Eventually.of_forall centeredBridgeBlocks_resolution
  support y hy := by
    obtain ⟨r, D, hr⟩ := mem_bridgeSections.mp hy
    refine ⟨r + 1, ?_⟩
    filter_upwards [hr] with L hL
    obtain ⟨h, eq⟩ := hL
    exact bridgeLocal_vanish (r := r) ⟨_, (centeredBridgeEquiv h D).property, eq.symm⟩
  cutoff _ pos := Eventually.of_forall fun _ v => bridgeLocal_bandCutoff pos v

end Lean4QIntegrability.Blockade
