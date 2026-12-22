module

public import Lean4QIntegrability.Core.Blockade.RingCharges

/-! # Commuting hierarchies on periodic blockade chains -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Blockade Filter

variable {H : BlockadeFamily .periodic} {r : ℕ} {w : ℕ → ℕ}

/-- A tower of fixed Hermitian densities suffices. The energy may have a
different presentation, and each commutator may have its own threshold.
Small rings on which a higher density does not fit are assigned zero. -/
theorem charges_of_ring_densities
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    (energy : H.EventuallyRingSum H.toPhysical.hamiltonian)
    (self : ∀ L hL, (H.hamiltonian L hL).IsHermitian)
    (exactEnergy : ∀ᶠ L in H.toPhysical.lengthFilter,
      (H.toPhysical.locality L.val L.property).ExactRange
        (H.toPhysical.hamiltonian L.val L.property) r)
    (first : r < w 0) (strict : StrictMono w)
    (D : ∀ a : ℕ, Op (Fin 2) (Fin (w a)))
    (herm : ∀ a, (D a).IsHermitian)
    (conserved : ∀ a, ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes) (fit : w a ≤ L), B ≤ L →
      (H.toPhysical.locality L hL).ExactRange (ringSum fit (D a)) (w a) ∧
      Commute (H.hamiltonian L hL) (ringSum fit (D a)))
    (pair : ∀ a b, ∃ B : ℕ, ∀ L ∈ H.sizes, ∀ (ha : w a ≤ L) (hb : w b ≤ L), B ≤ L →
      Commute (ringSum ha (D a)) (ringSum hb (D b)))
    (n : ℕ) : H.toPhysical.Charges n := by
  let X : ℕ → H.toPhysical.OperatorFamily :=
    fun a L _ => if h : w a ≤ L then ringSum h (D a) else 0
  have eq (a L) (hL : L ∈ H.sizes) (fit : w a ≤ L) :
      X a L hL = ringSum fit (D a) := dite_eq_left fit
  have valid (a) : ∀ᶠ L in H.toPhysical.lengthFilter,
      (H.toPhysical.locality L.val L.property).ExactRange (X a L.val L.property) (w a) ∧
      Commute (H.hamiltonian L.val L.property) (X a L.val L.property) := by
    obtain ⟨B, above⟩ := conserved a
    refine (H.toPhysical.eventually_length_iff _).mpr ⟨max B (w a), ?_⟩
    intro L hL h
    obtain ⟨large, fit⟩ := max_le_iff.mp h
    rw [eq a L hL fit]
    exact above L hL fit large
  let Q : ℕ → H.toPhysical.OperatorFamily
    | 0 => H.toPhysical.hamiltonian
    | a + 1 => X a
  let R : ℕ → ℕ
    | 0 => r
    | a + 1 => w a
  refine charges_of_exact_ringSums unbounded Q rfl ?_ ?_ (R := R) ?_ ?_ ?_ n
  · rintro (_ | a)
    · exact energy
    refine ⟨w a, D a, (H.toPhysical.eventually_length_iff _).mpr ⟨w a, ?_⟩⟩
    exact fun L hL fit => ⟨fit, eq a L hL fit⟩
  · rintro (_ | a) L hL
    · exact self L hL
    change (X a L hL).IsHermitian
    by_cases h : w a ≤ L
    · rw [eq a L hL h]
      exact ringSum_hermitian h (herm a)
    · simp [X, h]
  · apply strictMono_nat_of_lt_succ
    rintro (_ | a)
    · exact first
    · exact strict (Nat.lt_succ_self a)
  · rintro (_ | a)
    · exact exactEnergy
    · exact (valid a).mono fun _ h => h.1
  · rintro (_ | a) (_ | b)
    · exact .of_forall fun _ => Commute.refl _
    · exact (valid b).mono fun _ h => h.2
    · exact (valid a).mono fun _ h => h.2.symm
    obtain ⟨B, above⟩ := pair a b
    refine (H.toPhysical.eventually_length_iff _).mpr ⟨max B (max (w a) (w b)), ?_⟩
    intro L hL h
    obtain ⟨large, fit⟩ := max_le_iff.mp h
    obtain ⟨ha, hb⟩ := max_le_iff.mp fit
    change Commute (X a L hL) (X b L hL)
    rw [eq a L hL ha, eq b L hL hb]
    exact above L hL ha hb large

end
end Lean4QIntegrability.BlockadeFamily
