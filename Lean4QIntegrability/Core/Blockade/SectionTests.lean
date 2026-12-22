module

public import Lean4QIntegrability.Core.Blockade.BridgeSections
public import Lean4QIntegrability.Core.Blockade.ProjectionTests
public import Lean4QIntegrability.Core.Quasilocal.LocalProjections

/-! # From limits on all even rings to quasilocal density tests -/

@[expose] public section

namespace Lean4QIntegrability

open Blockade Filter Topology
open scoped InnerProductSpace

namespace Blockade

variable {L r : ℕ}

/-- Both conventions give zero when the ring is too small for the test. -/
theorem centeredTest_eq_inner (D : BridgeOperator (2 * r + 1)) (X : Phys .periodic L) :
    centeredTest D X = ⟪bridgeSection D L, hsVector X⟫_ℂ := by
  rw [centeredTest, bridgeSection]
  split
  · exact (inner_hsVector _ _).symm
  simp

end Blockade

namespace BlockadeFamily

variable (H : BlockadeFamily .periodic) (X : H.toPhysical.OperatorFamily)
  {x : ∀ L, HSFiber L}

/-- The allowed lengths may be any subsequence of the even rings. -/
theorem projectionTests_of_pairingLimits (even : ∀ L ∈ H.sizes, Even L)
    (limits : PairingLimits evenLengths bridgeSections x)
    (eq : ∀ᶠ L : H.sizes in H.toPhysical.lengthFilter,
      hsVector (X L.val L.property) = x L.val) : H.ProjectionTests X := by
  have grow : Tendsto (fun L : H.sizes => L.val) H.toPhysical.lengthFilter evenLengths :=
    tendsto_inf.mpr ⟨tendsto_comap, tendsto_principal.mpr
      (Eventually.of_forall fun L => even L.val L.property)⟩
  intro r D
  obtain ⟨z, hz⟩ := limits _ (bridgeSection_mem D)
  refine ⟨z, (hz.comp grow).congr' ?_⟩
  filter_upwards [eq] with L h
  change hsVector (X L.val L.property) = x L.val at h
  exact (congrArg (fun v => ⟪bridgeSection D L.val, v⟫_ℂ) h.symm).trans
    (centeredTest_eq_inner D (X L.val L.property)).symm

theorem projectionTests_of_approximable (even : ∀ L ∈ H.sizes, Even L)
    (hx : Approximable evenLengths bridgeSections x)
    (eq : ∀ᶠ L : H.sizes in H.toPhysical.lengthFilter,
      hsVector (X L.val L.property) = x L.val) : H.ProjectionTests X :=
  H.projectionTests_of_pairingLimits X even (innerLimits_bridgeSections.tests hx) eq

end BlockadeFamily
end Lean4QIntegrability
