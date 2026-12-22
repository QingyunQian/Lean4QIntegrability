module

public import Lean4QIntegrability.Core.LocalCharge.Comparison
public import Lean4QIntegrability.Core.Physical.Preserving
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section

namespace Lean4QIntegrability

open Locality

theorem PhysicalChainFamily.preserving_boundedBy {b : Boundary} (H : PhysicalChainFamily b) :
    EventuallyBoundedBy H.preservingLocality H.locality :=
  fun k => ⟨k, 0, fun L hL _ => H.preservingLocality_le L hL k⟩

namespace BlockadeFamily

variable (H : BlockadeFamily .periodic)

theorem locality_boundedBy_preserving :
    EventuallyBoundedBy H.toPhysical.locality H.toPhysical.preservingLocality :=
  fun k => ⟨k + 2, k + 2, fun L hL h => H.toPhysical_localSpace_le_preserving L hL h⟩

/-- On a ring long enough for the representative theorem, count independent
conserved directions modulo the identity and the Hamiltonian. -/
theorem chargeDimension_bounds (L : ℕ) (hL : L ∈ H.sizes) {k : ℕ} (h : k + 2 ≤ L) :
    let d := (H.toPhysical.locality L hL).chargeDimension (H.toPhysical.hamiltonian L hL)
    let dp := (H.toPhysical.preservingLocality L hL).chargeDimension (H.toPhysical.hamiltonian L hL)
    dp k ≤ d k ∧ d k ≤ dp (k + 2) :=
  ⟨chargeDimension_le (H.charge_space_bounds L hL h).1,
    chargeDimension_le (H.charge_space_bounds L hL h).2⟩

theorem uniformCharge_iff_preserving :
    UniformCharge H.toPhysical.locality H.toPhysical.hamiltonian ↔
      UniformCharge H.toPhysical.preservingLocality H.toPhysical.hamiltonian :=
  ⟨H.locality_boundedBy_preserving.uniformCharge, H.toPhysical.preserving_boundedBy.uniformCharge⟩

theorem eventuallyTrivial_iff_preserving :
    EventuallyTrivial H.toPhysical.locality H.toPhysical.hamiltonian ↔
      EventuallyTrivial H.toPhysical.preservingLocality H.toPhysical.hamiltonian :=
  ⟨H.toPhysical.preserving_boundedBy.eventuallyTrivial,
    H.locality_boundedBy_preserving.eventuallyTrivial⟩

theorem sizeDependentCharge_iff_preserving :
    SizeDependentCharge H.toPhysical.locality H.toPhysical.hamiltonian ↔
      SizeDependentCharge H.toPhysical.preservingLocality H.toPhysical.hamiltonian :=
  ⟨H.locality_boundedBy_preserving.sizeDependentCharge H.toPhysical.preserving_boundedBy,
    H.toPhysical.preserving_boundedBy.sizeDependentCharge H.locality_boundedBy_preserving⟩

end BlockadeFamily
end Lean4QIntegrability
