import Lean4QIntegrability.Criteria.NoHigherCompressedLocalCharges.Basic

open Lean4QIntegrability Lean4QIntegrability.NoHigherCompressedLocalCharges

namespace ReviewChecks

def refApplicable : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic =>
  2 ≤ H.dim ∧
  (∀ (m : ℕ), ∃ (L : ℕ), L ∈ H.sizes ∧ m ≤ L) ∧
  (∀ (L : ℕ) (hL : L ∈ H.sizes), Nonempty (H.Basis L hL)) ∧
  (∀ (L : ℕ) (hL : L ∈ H.sizes), Matrix.IsHermitian (H.hamiltonian L hL)) ∧
  (∃ (t M : ℕ), ∀ (L : ℕ) (hL : L ∈ H.sizes), M ≤ L → H.hamiltonian L hL ∈ H.localSpace L hL t)

def refProperty : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic =>
  ∀ (r : ℕ), Locality.IsInteractionRange H.sizes H.withinRange r →
    ∀ (k : ℕ), r < k → ∃ (B : ℕ),
      ∀ (L : ℕ) (hL : L ∈ H.sizes), B ≤ L →
        ∀ (Q : H.Phys L hL), Q ∈ H.localSpace L hL k →
          Commute (H.hamiltonian L hL) Q → Q ∈ H.localSpace L hL r

theorem applicableIff (H : PhysicalChainFamily .periodic) : periodic.applicable H ↔ refApplicable H :=
  Iff.rfl

/-- The registered property requires existence of an eventual finite bound. The
reference universally quantifies over the least such bound when one exists. -/
theorem propertyIffWithRange (H : PhysicalChainFamily .periodic) :
    periodic.property H ↔
      (∃ t, Locality.EventualRange H.sizes H.withinRange t) ∧ refProperty H := by
  change Satisfies H ↔ _
  constructor
  · rintro ⟨r, hr, bound⟩
    refine ⟨⟨r, hr.1⟩, ?_⟩
    intro s hs
    obtain rfl := hr.unique hs
    exact bound
  · rintro ⟨finite, bound⟩
    obtain ⟨r, hr, _⟩ := Locality.existsUnique_isInteractionRange finite
    exact ⟨r, hr, bound r hr⟩

theorem propertyIff (H : PhysicalChainFamily .periodic) (scope : periodic.applicable H) :
    periodic.property H ↔ refProperty H :=
  (propertyIffWithRange H).trans (and_iff_right scope.2.2.2.2)

/-- Without any eventual finite range the reference implication is vacuous.
Such a family is outside the common scope and fails the registered property. -/
theorem withoutEventualRange (H : PhysicalChainFamily .periodic)
    (noBound : ¬ ∃ t, Locality.EventualRange H.sizes H.withinRange t) :
    ¬ periodic.applicable H ∧ refProperty H ∧ ¬ periodic.property H :=
  ⟨fun scope => noBound scope.2.2.2.2,
    fun r hr => False.elim (noBound ⟨r, hr.1⟩),
    fun property => noBound ((propertyIffWithRange H).mp property).1⟩

end ReviewChecks
