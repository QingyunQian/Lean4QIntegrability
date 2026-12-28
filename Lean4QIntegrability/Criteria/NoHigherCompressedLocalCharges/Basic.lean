module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Physical.Locality

@[expose] public section

namespace Lean4QIntegrability.NoHigherCompressedLocalCharges

variable {b : Boundary}

/-- For each fixed higher range, one length threshold works for all physical charges.
The commuting operators may be arbitrary complex matrices. -/
def Satisfies (H : PhysicalChainFamily b) : Prop :=
  ∃ r : ℕ, Locality.IsInteractionRange H.sizes H.withinRange r ∧
    ∀ k : ℕ, r < k → ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes), B ≤ L →
      ∀ Q ∈ H.localSpace L hL k, Commute (H.hamiltonian L hL) Q → Q ∈ H.localSpace L hL r

def criterion (b : Boundary) : Criterion (PhysicalChainFamily b) where
  applicable := PhysicalChainFamily.LocalChargeScope
  property := Satisfies

def periodic : Criterion (PhysicalChainFamily .periodic) := criterion .periodic

end Lean4QIntegrability.NoHigherCompressedLocalCharges
