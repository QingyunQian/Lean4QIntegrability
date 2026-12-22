module

public import Lean4QIntegrability.Core.Blockade.BridgeGate

/-! # A full layer of separated flips enlarges each interval by at most one site per side -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L m : ℕ} (i : Fin L) {Q : Phys .periodic L}

/-- The fixed-endpoint algebra is closed under exponentiation. -/
theorem bridgeAlgebra_exp_mem (h : m + 2 ≤ L) (hq : Q ∈ bridgeAlgebra h i) :
    exp Q ∈ bridgeAlgebra h i :=
  exp_mem (R := ℂ) (s := bridgeAlgebra h i)
    ((bridgeAlgebra h i).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional) hq

/-- In a conjugation the part commuting with the observable drops out
when it also commutes with the other part of the generator. -/
private theorem conjugate_cancel {A B : Phys .periodic L} (ab : Commute A B)
    (qb : Commute Q B) (t : ℝ) :
    exp (t • (A + B)) * Q * exp ((-t) • (A + B)) =
      exp (t • A) * Q * exp ((-t) • A) := by
  rw [smul_add, smul_add, add_comm ((-t) • A),
    Matrix.exp_add_of_commute _ _ ((ab.smul_left t).smul_right t),
    Matrix.exp_add_of_commute _ _ ((ab.symm.smul_left (-t)).smul_right (-t)),
    mul_assoc (exp (t • A)), (qb.smul_right t).symm.exp_left.eq,
    ← mul_assoc, ← mul_assoc, mul_assoc _ (exp (t • B)), neg_smul t B,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • B)).neg_right,
    add_neg_cancel, exp_zero, mul_one]

variable (room : m + 2 + 2 ≤ L)

/-- If the altered part belongs to the enlarged algebra and the
removed part commutes with both it and the observable, the conjugate
belongs to the enlarged algebra. -/
theorem bridgeAlgebra_conjugate_split {A B : Phys .periodic L}
    (hq : Q ∈ bridgeAlgebra (by omega : m + 2 ≤ L) (Chain.offset i 1))
    (ha : A ∈ bridgeAlgebra room i) (ab : Commute A B) (qb : Commute Q B) (t : ℝ) :
    exp (t • (A + B)) * Q * exp ((-t) • (A + B)) ∈ bridgeAlgebra room i := by
  have gate (s : ℝ) : exp (s • A) ∈ bridgeAlgebra room i := by
    rw [← Complex.coe_smul]
    exact bridgeAlgebra_exp_mem i room ((bridgeAlgebra room i).smul_mem ha _)
  rw [conjugate_cancel ab qb]
  exact (bridgeAlgebra room i).mul_mem
    ((bridgeAlgebra room i).mul_mem (gate t) (bridgeAlgebra_mono room i hq)) (gate (-t))

/-- A layer of any number of separated flips enlarges the whole
interval just once. The set can be empty or a proper sublattice subset. -/
theorem bridgeAlgebra_conjugate_layer
    (hq : Q ∈ bridgeAlgebra (by omega : m + 2 ≤ L) (Chain.offset i 1))
    (s : Finset (Fin L))
    (separated : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q) (t : ℝ) :
    exp (t • ∑ j ∈ s, flip .periodic j) * Q *
      exp ((-t) • ∑ j ∈ s, flip .periodic j) ∈ bridgeAlgebra room i := by
  let inside := fun p => ∃ j : Fin (m + 2), Chain.offset i (j.val + 1) = p
  have small : m + 2 ≤ L := by omega
  rw [← Finset.sum_filter_add_sum_filter_not s inside]
  apply bridgeAlgebra_conjugate_split i room hq
  · refine (bridgeAlgebra room i).sum_mem fun p hp => ?_
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hp).2
    exact bridgeAlgebra_flip_mem room i j
  · refine Commute.sum_left _ _ _ fun p hp => Commute.sum_right _ _ _ fun q hq => ?_
    obtain ⟨sp, onP⟩ := Finset.mem_filter.mp hp
    obtain ⟨sq, offQ⟩ := Finset.mem_filter.mp hq
    have ne : p ≠ q := by rintro rfl; exact offQ onP
    exact flip_commute ne (separated p sp q sq ne) (separated q sq p sp ne.symm)
  refine Commute.sum_right _ _ _ fun p hp => bridgeAlgebra_commute_flip small _ hq p ?_
  intro j eq
  apply (Finset.mem_filter.mp hp).2
  refine ⟨j, ?_⟩
  rw [← eq]
  apply Fin.ext
  simp only [Chain.shift_apply, Chain.offset_val, Nat.mod_add_mod,
    Nat.add_right_comm i.val 1 j.val, Nat.add_assoc]

/-- Any subset of a single sublattice of an even ring is separated,
including across the seam. -/
theorem separated_of_same_parity (even : Even L) (s : Finset (Fin L))
    (parity : ∀ p ∈ s, ∀ q ∈ s, Even p.val ↔ Even q.val) :
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q := by
  rintro p hp _ hq _ rfl
  have same := parity p hp _ hq
  rw [Nat.even_iff, Nat.even_iff, Chain.offset_val] at same
  rw [Nat.even_iff] at even
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt p.isLt) with h | h
  · rw [Nat.mod_eq_of_lt h] at same
    omega
  · rw [show p.val + 1 = L from h, Nat.mod_self] at same
    omega

theorem bridgeAlgebra_conjugate_evenFlips
    (hq : Q ∈ bridgeAlgebra (by omega : m + 2 ≤ L) (Chain.offset i 1)) (even : Even L) (t : ℝ) :
    exp (t • evenFlips L) * Q * exp ((-t) • evenFlips L) ∈ bridgeAlgebra room i := by
  let s := Finset.univ.filter (fun j : Fin L => Even j.val)
  have sub (j : Fin L) (hj : j ∈ s) := (Finset.mem_filter.mp hj).2
  have sep := separated_of_same_parity even s fun p hp q hq => iff_of_true (sub p hp) (sub q hq)
  simpa only [evenFlips, s, Finset.sum_filter] using bridgeAlgebra_conjugate_layer i room hq s sep t

theorem bridgeAlgebra_conjugate_oddFlips
    (hq : Q ∈ bridgeAlgebra (by omega : m + 2 ≤ L) (Chain.offset i 1)) (even : Even L) (t : ℝ) :
    exp (t • oddFlips L) * Q * exp ((-t) • oddFlips L) ∈ bridgeAlgebra room i := by
  let s := Finset.univ.filter (fun j : Fin L => ¬Even j.val)
  have sub (j : Fin L) (hj : j ∈ s) := (Finset.mem_filter.mp hj).2
  have sep := separated_of_same_parity even s fun p hp q hq => iff_of_false (sub p hp) (sub q hq)
  simpa only [oddFlips, s, Finset.sum_filter, ite_not] using
    bridgeAlgebra_conjugate_layer i room hq s sep t

end
end Lean4QIntegrability.Blockade
