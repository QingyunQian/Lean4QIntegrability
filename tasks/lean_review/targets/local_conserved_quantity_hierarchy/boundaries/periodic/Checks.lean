import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic

open Lean4QIntegrability Lean4QIntegrability.LocalConservedQuantityHierarchy

namespace ReviewChecks

def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  (∀ M : ℕ, ∃ N : ℕ, N ∈ H.sizes ∧ M ≤ N) ∧
  2 ≤ H.dim ∧
  (∀ (N : ℕ) (hN : N ∈ H.sizes), Matrix.IsHermitian (H.hamiltonian N hN)) ∧
  (∃ (t : ℕ) (T : ℕ), ∀ (N : ℕ) (hN : N ∈ H.sizes), T ≤ N → H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N t)

def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  let eventualRange := fun t : ℕ => ∃ T : ℕ, ∀ (N : ℕ) (hN : N ∈ H.sizes), T ≤ N → H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N t
  ∃ r : ℕ, eventualRange r ∧ (∀ t : ℕ, eventualRange t → r ≤ t) ∧
    ∃ (k : ℕ → ℕ) (B : ℕ → ℕ),
    ∃ Q : (N : ℕ) → N ∈ H.sizes → (a : ℕ) → 1 ≤ a → B a ≤ N → Op (Fin H.dim) (Fin N),
      r < k 1 ∧
      (∀ (a : ℕ) (_ha : 1 ≤ a), k a < k (a + 1) ∧ 2 * k a ≤ B a) ∧
      (∀ (N : ℕ) (hN : N ∈ H.sizes) (a : ℕ) (ha : 1 ≤ a) (hB : B a ≤ N),
        let q := Q N hN a ha hB
        Matrix.IsHermitian q ∧ Chain.IsLocalCharge .periodic (k a) (H.hamiltonian N hN) q ∧ q ∉ Chain.rangeLE (Fin H.dim) .periodic N (k a - 1)) ∧
      (∀ (N : ℕ) (hN : N ∈ H.sizes) (a : ℕ) (ha : 1 ≤ a) (hBa : B a ≤ N) (c : ℕ) (hc : 1 ≤ c) (hBc : B c ≤ N),
        Commute (Q N hN a ha hBa) (Q N hN c hc hBc))

theorem applicableIff (H : ChainFamily .periodic) : periodic.applicable H ↔ refApplicable H := by
  change Applicable H ↔ refApplicable H
  unfold Applicable EventualRangeBound refApplicable
  tauto

theorem propertyIff (H : ChainFamily .periodic) : periodic.property H ↔ refProperty H := by
  change Satisfies H ↔ refProperty H
  classical
  constructor
  · rintro ⟨r, ⟨bound, minimal⟩, k, B, first, step, witnesses⟩
    choose Q hQ hComm using witnesses
    have least (t : ℕ) (ht : EventualRangeBound H t) : r ≤ t :=
      Nat.le_of_not_gt (fun h => minimal t h ht)
    exact ⟨r, bound, least, k, B, fun N hN a ha hB => Q N hN ⟨a, ha, hB⟩,
      first, step, fun N hN a ha hB => hQ N hN ⟨a, ha, hB⟩,
      fun N hN a ha hBa c hc hBc => hComm N hN ⟨a, ha, hBa⟩ ⟨c, hc, hBc⟩⟩
  · rintro ⟨r, bound, least, k, B, Q, first, step, hQ, hComm⟩
    have minimal (t : ℕ) (ht : t < r) : ¬ EventualRangeBound H t :=
      fun hb => (Nat.not_le_of_lt ht) (least t hb)
    refine ⟨r, ⟨bound, minimal⟩, k, B, first, step, fun N hN => ⟨?_, ?_, ?_⟩⟩
    · exact fun a => Q N hN a.val a.property.1 a.property.2
    · exact fun a => hQ N hN a.val a.property.1 a.property.2
    · exact fun a c => hComm N hN a.val a.property.1 a.property.2
        c.val c.property.1 c.property.2

end ReviewChecks
