module

public import Lean4QIntegrability.Core.LocalCharge.Basic
public import Lean4QIntegrability.Criteria.NoHigherCompressedLocalCharges.Basic

@[expose] public section

namespace Lean4QIntegrability.NoHigherCompressedLocalCharges

variable {b : Boundary}

/-- The equivalent formulation by equality of the compressed charge spaces. -/
theorem satisfies_iff_stability (H : PhysicalChainFamily b) :
    Satisfies H ↔
      ∃ r : ℕ, Locality.IsInteractionRange H.sizes H.withinRange r ∧
        ∀ k : ℕ, r < k → ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes), B ≤ L →
          ((H.locality L hL).charges (H.hamiltonian L hL)).space k =
            ((H.locality L hL).charges (H.hamiltonian L hL)).space r := by
  constructor
  · rintro ⟨r, hr, bound⟩
    refine ⟨r, hr, fun k hk => ?_⟩
    obtain ⟨B, hB⟩ := bound k hk
    exact ⟨B, fun L hL large => (Locality.charges_eq_iff hk.le).mpr (hB L hL large)⟩
  · rintro ⟨r, hr, stable⟩
    refine ⟨r, hr, fun k hk => ?_⟩
    obtain ⟨B, hB⟩ := stable k hk
    exact ⟨B, fun L hL large => (Locality.charges_eq_iff hk.le).mp (hB L hL large)⟩

end Lean4QIntegrability.NoHigherCompressedLocalCharges
