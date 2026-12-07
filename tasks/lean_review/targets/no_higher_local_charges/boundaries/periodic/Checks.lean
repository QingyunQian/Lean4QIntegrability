import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples

open Lean4QIntegrability Lean4QIntegrability.NoHigherLocalCharges

namespace ReviewChecks

def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  (∀ (M : ℕ), ∃ (N : ℕ), N ∈ H.sizes ∧ M ≤ N) ∧
  2 ≤ H.dim ∧
  (∀ (N : ℕ) (hN : N ∈ H.sizes), Matrix.IsHermitian (H.hamiltonian N hN)) ∧
  (∃ (t B : ℕ), ∀ (N : ℕ) (hN : N ∈ H.sizes) (_ : B ≤ N),
    H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N t)

def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  let eventualRange := fun t : ℕ =>
    ∃ (B : ℕ), ∀ (N : ℕ) (hN : N ∈ H.sizes) (_ : B ≤ N),
      H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N t
  ∃ (r : ℕ), eventualRange r ∧
    (∀ (t : ℕ), eventualRange t → r ≤ t) ∧
    (∀ (k : ℕ) (_ : r < k), ∃ (B : ℕ),
      ∀ (N : ℕ) (hN : N ∈ H.sizes) (_ : B ≤ N) (Q : Op (Fin H.dim) (Fin N)),
        Chain.IsLocalCharge .periodic k (H.hamiltonian N hN) Q →
        Q ∈ Chain.rangeLE (Fin H.dim) .periodic N r)

theorem applicableIff (H : ChainFamily .periodic) : periodic.applicable H ↔ refApplicable H := by
  constructor
  · rintro ⟨dim, sizes, herm, finiteRange⟩
    exact ⟨sizes, dim, herm, finiteRange⟩
  · rintro ⟨sizes, dim, herm, finiteRange⟩
    exact ⟨dim, sizes, herm, finiteRange⟩

theorem propertyIff (H : ChainFamily .periodic) : periodic.property H ↔ refProperty H := by
  constructor
  · rintro ⟨r, ⟨hr, least⟩, absence⟩
    exact ⟨r, hr, fun _ ht => least ht, absence⟩
  · rintro ⟨r, hr, least, absence⟩
    exact ⟨r, ⟨hr, fun {t} ht => least t ht⟩, absence⟩


theorem halfSizeWindow (H : ChainFamily .periodic) (hr : IsInteractionRange H 2)
    (exc : ∀ N (hN : N ∈ H.sizes) ℓ, 3 ≤ ℓ → 2 * ℓ ≤ N →
      ∀ Q, Commute (H.hamiltonian N hN) Q → ¬ HasExactRange .periodic Q ℓ) :
    periodic.property H := of_half_size_window hr exc

theorem cofinalThree (H : ChainFamily .periodic) (hr : IsInteractionRange H 2)
    (wit : ∀ B : ℕ, ∃ N, ∃ hN : N ∈ H.sizes, B ≤ N ∧
      ∃ Q, Commute (H.hamiltonian N hN) Q ∧ HasExactRange .periodic Q 3) :
    ¬ periodic.property H := not_of_cofinal_range_three hr wit

theorem zeroCase (H : ChainFamily .periodic) (hd : 2 ≤ H.dim)
    (sizes : ∀ B : ℕ, ∃ N ∈ H.sizes, B ≤ N)
    (zeroH : ∀ N (hN : N ∈ H.sizes), H.hamiltonian N hN = 0) :
    periodic.applicable H ∧ ¬ periodic.property H := by
  refine ⟨⟨hd, sizes, ?_, 0, (zero_interaction_range zeroH).1⟩, zero_fails hd sizes zeroH⟩
  intro N hN
  rw [zeroH N hN]
  exact Matrix.isHermitian_zero

theorem scopeInhabited : ∃ H, periodic.applicable H := by
  let H : ChainFamily .periodic := ⟨2, {N | 0 < N}, fun _ h => h, fun _ _ => 0⟩
  exact ⟨H, (zeroCase H (by decide)
    (fun B => ⟨B+1, Nat.zero_lt_succ _, Nat.le_succ _⟩) (fun _ _ => rfl)).1⟩

end ReviewChecks
