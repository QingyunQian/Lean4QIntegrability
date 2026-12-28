module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Physical.Locality

@[expose] public section

namespace Lean4QIntegrability.CompressedLocalConservedQuantityHierarchy

/-- Positive indices whose own length thresholds have been reached. -/
abbrev Available (threshold : ℕ → ℕ) (L : ℕ) :=
  {a : ℕ // 1 ≤ a ∧ threshold a ≤ L}

/-- The ranges and thresholds are fixed across lengths. At each length, one choice of
physical operators must witness all the required ranges and commutation relations. -/
def Satisfies {b : Boundary} (H : PhysicalChainFamily b) : Prop :=
  ∃ r : ℕ, Locality.IsInteractionRange H.sizes H.withinRange r ∧
    ∃ range threshold : ℕ → ℕ,
      r < range 1 ∧
      (∀ a : ℕ, 1 ≤ a → range a < range (a + 1) ∧ 2 * range a ≤ threshold a) ∧
      ∀ L (hL : L ∈ H.sizes),
        ∃ Q : Available threshold L → H.Phys L hL,
          (∀ a, (Q a).IsHermitian ∧
            (H.locality L hL).ExactRange (Q a) (range a.val) ∧
            Commute (H.hamiltonian L hL) (Q a)) ∧
          ∀ a c, Commute (Q a) (Q c)

def criterion (b : Boundary) : Criterion (PhysicalChainFamily b) where
  applicable := PhysicalChainFamily.LocalChargeScope
  property := Satisfies

def periodic : Criterion (PhysicalChainFamily .periodic) := criterion .periodic

end Lean4QIntegrability.CompressedLocalConservedQuantityHierarchy
