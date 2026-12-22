module

public import Lean4QIntegrability.Core.Blockade.SectionTransport
public import Lean4QIntegrability.Core.Blockade.SplitEnergyTests

/-! # Quasilocality from transfer of the finite split generators -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Blockade MatrixPath

namespace Blockade

/-- At a fixed signed displacement the adjoint transport transfers
norm approximations to limits of all fixed local pairings. -/
theorem pairingLimits_signedSplitEnergyTerm (d : ℤ) {t : ℝ} (ht : 0 ≤ t)
    (action : SplitGeneratorPreserves t) :
    PairingLimits evenLengths bridgeSections
      (fun L => hsVector (signedSplitEnergyTerm d t ht L)) := by
  simp only [hsVector_signedSplitEnergyTerm]
  exact pairingLimits_star_hsSplitTransport ht action (approximable_signedSplitLogTerm d ht)

theorem pairingLimits_splitEnergyPair_of_preserves {t : ℝ} (ht : 0 ≤ t)
    (action : SplitGeneratorPreserves t) :
    PairingLimits evenLengths bridgeSections (fun L => hsVector (splitEnergyPair t ht L)) :=
  pairingLimits_splitEnergyPair ht (pairingLimits_signedSplitEnergyTerm 0 ht action)
    (pairingLimits_signedSplitEnergyTerm 1 ht action)

end Blockade

/-- Quasilocality for the transported logarithm on any allowed even
lengths, conditional on transfer of all finite generator compressions. -/
theorem BlockadeFamily.ql_transportedLog_of_preserves (H : BlockadeFamily .periodic)
    (even : ∀ L ∈ H.sizes, Even L) {t : ℝ} (ht : 0 ≤ t) {A : H.toPhysical.OperatorFamily}
    (eqA : ∀ L hL, A L hL = transportedLog (evenFlips L) (oddFlips L) t ht)
    (action : SplitGeneratorPreserves t) : H.toPhysical.QL A :=
  H.ql_transportedLog_of_pairingLimits even ht eqA
    (pairingLimits_splitEnergyPair_of_preserves ht action)



end
end Lean4QIntegrability
