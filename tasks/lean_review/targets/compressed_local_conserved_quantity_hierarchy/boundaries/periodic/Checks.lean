import Lean4QIntegrability.Criteria.CompressedLocalConservedQuantityHierarchy.Basic

open Lean4QIntegrability Lean4QIntegrability.CompressedLocalConservedQuantityHierarchy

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
  ∃ (r : ℕ), Locality.IsInteractionRange H.sizes (fun (L : ℕ) (hL : L ∈ H.sizes) (t : ℕ) => H.hamiltonian L hL ∈ H.localSpace L hL t) r ∧
    ∃ (k B : ℕ → ℕ), r < k 0 ∧
      (∀ (a : ℕ), k a < k (a + 1) ∧ 2 * k a ≤ B a) ∧
      (∀ (L : ℕ) (hL : L ∈ H.sizes),
        ∃ (Q : {a : ℕ // B a ≤ L} → H.Phys L hL),
          (∀ (a : {a : ℕ // B a ≤ L}),
            Matrix.IsHermitian (Q a) ∧
            (Q a ∈ H.localSpace L hL (k a.val) ∧ Q a ∉ H.localSpace L hL (k a.val - 1)) ∧
            Commute (H.hamiltonian L hL) (Q a)) ∧
          (∀ (a c : {a : ℕ // B a ≤ L}), Commute (Q a) (Q c)))

theorem applicableIff (H : PhysicalChainFamily .periodic) : periodic.applicable H ↔ refApplicable H :=
  Iff.rfl

theorem propertyIff (H : PhysicalChainFamily .periodic) : periodic.property H ↔ refProperty H := by
  change Satisfies H ↔ refProperty H
  constructor
  · rintro ⟨r, hr, k, B, first, step, witnesses⟩
    refine ⟨r, hr, fun a => k (a + 1), fun a => B (a + 1), first,
      fun a => step (a + 1) (Nat.succ_pos a), ?_⟩
    intro L hL
    obtain ⟨Q, hQ, pair⟩ := witnesses L hL
    let index (a : {a : ℕ // B (a + 1) ≤ L}) : Available B L :=
      ⟨a.val + 1, Nat.succ_pos _, a.property⟩
    refine ⟨fun a => Q (index a), fun a => ?_, fun a c => pair (index a) (index c)⟩
    obtain ⟨herm, exactRange, comm⟩ := hQ (index a)
    exact ⟨herm, exactRange.2, comm⟩
  · rintro ⟨r, hr, k, B, first, step, witnesses⟩
    have positive (a : ℕ) : 1 ≤ k a := by
      induction a with
      | zero => exact Nat.zero_lt_of_lt first
      | succ a ih => exact ih.trans (step a).1.le
    refine ⟨r, hr, fun a => k (a - 1), fun a => B (a - 1), first, ?_, ?_⟩
    · intro a ha
      simpa only [Nat.sub_add_cancel ha, Nat.add_sub_cancel] using step (a - 1)
    · intro L hL
      obtain ⟨Q, hQ, pair⟩ := witnesses L hL
      let index (a : Available (fun a => B (a - 1)) L) : {a : ℕ // B a ≤ L} :=
        ⟨a.val - 1, a.property.2⟩
      refine ⟨fun a => Q (index a), fun a => ?_, fun a c => pair (index a) (index c)⟩
      obtain ⟨herm, bounds, comm⟩ := hQ (index a)
      exact ⟨herm, ⟨positive _, bounds⟩, comm⟩

end ReviewChecks
