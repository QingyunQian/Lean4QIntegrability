module

public import Lean4QIntegrability.Core.Blockade.LocalityAdapter
public import Lean4QIntegrability.Core.Physical.Adapters

@[expose] public section

namespace Lean4QIntegrability

variable {b : Boundary}

namespace PhysicalChainFamily

variable (H : PhysicalChainFamily b) (L : ℕ) (hL : L ∈ H.sizes)

/-- Use the same compression at every range on a given chain. -/
noncomputable def locality : Locality (H.Phys L hL) :=
  (Chain.locality (Fin H.dim) b L).map (H.compress L hL)

@[simp] theorem locality_space (k : ℕ) :
    (H.locality L hL).space k = H.localSpace L hL k := rfl

/-- Bound the whole Hamiltonian, including boundary terms, after compression. -/
def withinRange (r : ℕ) : Prop :=
  H.hamiltonian L hL ∈ H.localSpace L hL r

theorem withinRange_mono : Monotone (H.withinRange L hL) :=
  (H.locality L hL).mem_mono _

/-- Shared scope of the two compressed local charge criteria. An allowed physical
space may be one-dimensional. No translation symmetry or uniform size threshold
for different charge ranges is required. -/
def LocalChargeScope : Prop :=
  2 ≤ H.dim ∧
  (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧
  (∀ N (h : N ∈ H.sizes), Nonempty (H.Basis N h)) ∧
  (∀ N (h : N ∈ H.sizes), (H.hamiltonian N h).IsHermitian) ∧
  ∃ t, Locality.EventualRange H.sizes H.withinRange t

theorem LocalChargeScope.existsUnique_range {H : PhysicalChainFamily b}
    (h : H.LocalChargeScope) :
    ∃! r, Locality.IsInteractionRange H.sizes H.withinRange r :=
  Locality.existsUnique_isInteractionRange h.2.2.2.2

end PhysicalChainFamily

private theorem eventualRange_congr {S : Set ℕ} {F G : (L : ℕ) → L ∈ S → ℕ → Prop}
    (r : ℕ) (h : ∀ L hL, F L hL r ↔ G L hL r) :
    Locality.EventualRange S F r ↔ Locality.EventualRange S G r := by
  unfold Locality.EventualRange
  simp_rw [h]

namespace ChainFamily

variable (H : ChainFamily b)

@[simp] theorem toPhysical_withinRange (L : ℕ) (hL : L ∈ H.sizes) (r : ℕ) :
    H.toPhysical.withinRange L hL r ↔ H.withinRange L hL r := by
  unfold PhysicalChainFamily.withinRange
  rw [toPhysical_localSpace]
  rfl

theorem toPhysical_eventualRange (r : ℕ) :
    Locality.EventualRange H.toPhysical.sizes H.toPhysical.withinRange r ↔
      Locality.EventualRange H.sizes H.withinRange r :=
  eventualRange_congr r (fun L hL => H.toPhysical_withinRange L hL r)

/-- On a full tensor product nonemptiness follows from the on-site dimension. -/
theorem toPhysical_localChargeScope :
    H.toPhysical.LocalChargeScope ↔
      2 ≤ H.dim ∧ (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧
      (∀ N (h : N ∈ H.sizes), (H.hamiltonian N h).IsHermitian) ∧
      ∃ t, Locality.EventualRange H.sizes H.withinRange t := by
  constructor
  · rintro ⟨hd, hu, _, hh, t, ht⟩
    exact ⟨hd, hu, hh, t, (H.toPhysical_eventualRange t).mp ht⟩
  · rintro ⟨hd, hu, hh, t, ht⟩
    refine ⟨hd, hu, ?_, hh, t, (H.toPhysical_eventualRange t).mpr ht⟩
    exact fun N _ => ⟨(fun _ : Fin N => (⟨0, by omega⟩ : Fin H.dim))⟩

end ChainFamily

namespace BlockadeFamily

variable (H : BlockadeFamily b)

@[simp] theorem toPhysical_withinRange (L : ℕ) (hL : L ∈ H.sizes) (r : ℕ) :
    H.toPhysical.withinRange L hL r ↔ H.withinRange L hL r := by
  unfold PhysicalChainFamily.withinRange
  rw [toPhysical_localSpace]
  rfl

theorem toPhysical_eventualRange (r : ℕ) :
    Locality.EventualRange H.toPhysical.sizes H.toPhysical.withinRange r ↔
      Locality.EventualRange H.sizes H.withinRange r :=
  eventualRange_congr r (fun L hL => H.toPhysical_withinRange L hL r)

/-- The all-vacant configuration witnesses nonemptiness for every boundary. -/
theorem toPhysical_localChargeScope :
    H.toPhysical.LocalChargeScope ↔
      (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧
      (∀ N (h : N ∈ H.sizes), (H.hamiltonian N h).IsHermitian) ∧
      ∃ t, Locality.EventualRange H.sizes H.withinRange t := by
  constructor
  · rintro ⟨_, hu, _, hh, t, ht⟩
    exact ⟨hu, hh, t, (H.toPhysical_eventualRange t).mp ht⟩
  · rintro ⟨hu, hh, t, ht⟩
    refine ⟨le_rfl, hu, ?_, hh, t, (H.toPhysical_eventualRange t).mpr ht⟩
    exact fun N _ => ⟨(⟨fun _ => 0, fun _ _ => Or.inl rfl⟩ : Blockade.Basis b N)⟩

end BlockadeFamily
end Lean4QIntegrability
