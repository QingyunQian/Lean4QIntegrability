module

public import Lean4QIntegrability.Core.Blockade.Representative
public import Lean4QIntegrability.Core.LocalCharge.Basic
public import Lean4QIntegrability.Core.Physical.Locality

@[expose] public section

namespace Lean4QIntegrability

namespace PhysicalChainFamily

variable {b : Boundary} (H : PhysicalChainFamily b) (L : ℕ) (hL : L ∈ H.sizes)

/-- Require a representative commuting with the physical projector before taking
the image under compression. This preserves both the physical space and its orthogonal
complement, even for a representative that is not self-adjoint. -/
noncomputable def preservingLocality : Locality (H.Phys L hL) :=
  ((Chain.locality (Fin H.dim) b L).charges (Physical.projector (H.J L hL))).map
    (H.compress L hL)

theorem mem_preservingLocality {k : ℕ} {Q : H.Phys L hL} :
    Q ∈ (H.preservingLocality L hL).space k ↔
      ∃ A ∈ Chain.rangeLE (Fin H.dim) b L k,
        Commute A (Physical.projector (H.J L hL)) ∧ H.compress L hL A = Q := by
  constructor
  · rintro ⟨A, ha, he⟩
    obtain ⟨hA, hc⟩ := Locality.mem_charges.mp ha
    exact ⟨A, hA, hc.symm, he⟩
  · rintro ⟨A, hA, hc, he⟩
    exact ⟨A, Locality.mem_charges.mpr ⟨hA, hc.symm⟩, he⟩

theorem preservingLocality_le (k : ℕ) :
    (H.preservingLocality L hL).space k ≤ H.localSpace L hL k := by
  intro Q hQ
  obtain ⟨A, hA, _, he⟩ := (H.mem_preservingLocality L hL).mp hQ
  exact ⟨A, hA, he⟩

/-- Range of the Hamiltonian measured with projector-commuting representatives. -/
def withinPreservingRange (r : ℕ) : Prop :=
  H.hamiltonian L hL ∈ (H.preservingLocality L hL).space r

theorem eventualRange_of_preserving {r : ℕ}
    (h : Locality.EventualRange H.sizes H.withinPreservingRange r) :
    Locality.EventualRange H.sizes H.withinRange r := by
  obtain ⟨B, hb⟩ := h
  exact ⟨B, fun N hN hn => H.preservingLocality_le N hN r (hb N hN hn)⟩

end PhysicalChainFamily

/-- With the identity embedding every ambient representative commutes with the projector. -/
theorem ChainFamily.toPhysical_preservingLocality {b : Boundary} (H : ChainFamily b)
    (L : ℕ) (hL : L ∈ H.sizes) (k : ℕ) :
    (H.toPhysical.preservingLocality L hL).space k = Chain.rangeLE (Fin H.dim) b L k := by
  apply le_antisymm
  · rw [← H.toPhysical_localSpace L hL k]
    exact H.toPhysical.preservingLocality_le L hL k
  · intro A ha
    apply (H.toPhysical.mem_preservingLocality L hL).mpr
    refine ⟨A, ha, ?_, H.toPhysical_compress L hL A⟩
    have h : Physical.projector (1 : Op (Fin H.dim) (Fin L)) = 1 := by
      simp [Physical.projector]
    exact h.symm ▸ Commute.one_right A

namespace BlockadeFamily

variable (H : BlockadeFamily .periodic)

/-- Each compressed local operator on a blockade ring has a projector-commuting
representative with at most one extra site on either end. -/
theorem toPhysical_localSpace_le_preserving (L : ℕ) (hL : L ∈ H.sizes)
    {k : ℕ} (h : k + 2 ≤ L) :
    H.toPhysical.localSpace L hL k ≤ (H.toPhysical.preservingLocality L hL).space (k + 2) := by
  intro Q hQ
  rw [toPhysical_localSpace] at hQ
  obtain ⟨A, hA, hc, he⟩ := Blockade.exists_representative h hQ
  exact (H.toPhysical.mem_preservingLocality L hL).mpr
    ⟨A, hA, hc, (H.toPhysical_compress L hL A).trans he⟩

theorem eventual_preserving_of_range {r : ℕ}
    (h : Locality.EventualRange H.sizes H.withinRange r) :
    Locality.EventualRange H.sizes H.toPhysical.withinPreservingRange (r + 2) := by
  obtain ⟨B, hb⟩ := h
  refine ⟨max B (r + 2), fun L hL hn => ?_⟩
  apply H.toPhysical_localSpace_le_preserving L hL ((le_max_right _ _).trans hn)
  exact (H.toPhysical_withinRange L hL r).mpr (hb L hL ((le_max_left _ _).trans hn))

/-- A uniform finite bound for the Hamiltonian exists under either convention
as soon as it exists under the other. The bounds need not be the same. -/
theorem eventualRange_iff_exists_preserving :
    (∃ r, Locality.EventualRange H.sizes H.withinRange r) ↔
      ∃ s, Locality.EventualRange H.sizes H.toPhysical.withinPreservingRange s := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r + 2, H.eventual_preserving_of_range hr⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (H.toPhysical_eventualRange s).mp (H.toPhysical.eventualRange_of_preserving hs)⟩

/-- The two least eventual bounds differ by at most two. The estimate makes no
assumption that exact ranges are unchanged. -/
theorem interactionRange_bounds {r s : ℕ}
    (hr : Locality.IsInteractionRange H.sizes H.withinRange r)
    (hs : Locality.IsInteractionRange H.sizes H.toPhysical.withinPreservingRange s) :
    r ≤ s ∧ s ≤ r + 2 :=
  ⟨hr.2 ((H.toPhysical_eventualRange s).mp (H.toPhysical.eventualRange_of_preserving hs.1)),
    hs.2 (H.eventual_preserving_of_range hr.1)⟩

/-- The same two-site allowance works for the conserved subspaces. Conservation
is tested on the physical space in both cases. -/
theorem charge_space_bounds (L : ℕ) (hL : L ∈ H.sizes) {k : ℕ} (h : k + 2 ≤ L) :
    let Z := (H.toPhysical.locality L hL).charges (H.toPhysical.hamiltonian L hL)
    let Zp := (H.toPhysical.preservingLocality L hL).charges (H.toPhysical.hamiltonian L hL)
    Zp.space k ≤ Z.space k ∧ Z.space k ≤ Zp.space (k + 2) := by
  constructor
  · intro Q hQ
    obtain ⟨hQ, hc⟩ := Locality.mem_charges.mp hQ
    exact Locality.mem_charges.mpr ⟨H.toPhysical.preservingLocality_le L hL k hQ, hc⟩
  · intro Q hQ
    obtain ⟨hQ, hc⟩ := Locality.mem_charges.mp hQ
    exact Locality.mem_charges.mpr ⟨H.toPhysical_localSpace_le_preserving L hL h hQ, hc⟩

end BlockadeFamily
end Lean4QIntegrability
