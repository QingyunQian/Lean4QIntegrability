module

public import Lean4QIntegrability.Core.Blockade.BridgeLayer

/-! # Nested centered regions, with a free terminal physical layer -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open NormedSpace

variable {L r : ℕ}

/-- The site at displacement `-r` from the marked origin. -/
def centeredStart (pos : 0 < L) (r : ℕ) : Fin L :=
  Chain.offset ⟨0, pos⟩ (L - r)

theorem centeredStart_next (pos : 0 < L) (hr : r + 1 ≤ L) :
    Chain.offset (centeredStart pos (r + 1)) 1 = centeredStart pos r := by
  apply Fin.ext
  simp only [centeredStart, Chain.offset_val, Nat.zero_add, Nat.mod_add_mod]
  rw [show L - (r + 1) + 1 = L - r by omega]

/-- For positive interior radii use a segment whose two boundary sites
are fixed. Radius zero consists of scalars if it precedes the last layer.
At and beyond the integer half-length the whole physical algebra is free. -/
def centeredBridgeAlgebra (L r : ℕ) : StarSubalgebra ℂ (Phys .periodic L) :=
  if hr : r < L / 2 then
    match r with
    | 0 => ⊥
    | n + 1 => bridgeAlgebra (by omega : 2 * n + 1 + 2 ≤ L) (centeredStart (by omega) (n + 1))
  else ⊤

theorem centeredBridgeAlgebra_terminal (hr : L / 2 ≤ r) :
    centeredBridgeAlgebra L r = ⊤ := by
  rw [centeredBridgeAlgebra, dite_eq_right (not_lt.mpr hr)]

theorem centeredBridgeAlgebra_zero (hl : 2 ≤ L) :
    centeredBridgeAlgebra L 0 = ⊥ := by
  rw [centeredBridgeAlgebra, dite_eq_left (by omega)]

theorem centeredBridgeAlgebra_succ (hr : r + 1 < L / 2) :
    centeredBridgeAlgebra L (r + 1) =
      bridgeAlgebra (by omega : 2 * r + 1 + 2 ≤ L) (centeredStart (by omega) (r + 1)) := by
  rw [centeredBridgeAlgebra, dite_eq_left hr]

theorem centeredBridgeAlgebra_mono (L : ℕ) : Monotone (centeredBridgeAlgebra L) := by
  apply monotone_nat_of_le_succ
  intro r
  by_cases full : L / 2 ≤ r + 1
  · rw [centeredBridgeAlgebra_terminal full]
    exact le_top
  cases r with
  | zero =>
    rw [centeredBridgeAlgebra_zero (by omega)]
    exact bot_le
  | succ n =>
    rw [centeredBridgeAlgebra_succ (by omega), centeredBridgeAlgebra_succ (by omega)]
    have inc := bridgeAlgebra_mono (by omega : 2 * n + 1 + 2 + 2 ≤ L)
      (centeredStart (by omega) (n + 1 + 1))
    rw [centeredStart_next _ (by omega)] at inc
    exact inc

variable {Q : Phys .periodic L}

/-- Across the whole filtration the conjugation still costs at most
one radius. The first step acts on scalars and the last may be arbitrary. -/
theorem centeredBridgeAlgebra_conjugate_layer (hq : Q ∈ centeredBridgeAlgebra L r)
    (s : Finset (Fin L)) (separated : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q) (t : ℝ) :
    exp (t • ∑ j ∈ s, flip .periodic j) * Q * exp ((-t) • ∑ j ∈ s, flip .periodic j)
      ∈ centeredBridgeAlgebra L (r + 1) := by
  by_cases full : L / 2 ≤ r + 1
  · rw [centeredBridgeAlgebra_terminal full]
    exact trivial
  cases r with
  | zero =>
    rw [centeredBridgeAlgebra_zero (by omega), StarSubalgebra.mem_bot] at hq
    obtain ⟨z, rfl⟩ := hq
    let A := ∑ j ∈ s, flip .periodic j
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      neg_smul, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • A)).neg_right,
      add_neg_cancel, exp_zero]
    exact (centeredBridgeAlgebra L (0 + 1)).smul_mem (centeredBridgeAlgebra _ _).one_mem _
  | succ n =>
    rw [centeredBridgeAlgebra_succ (by omega)] at hq ⊢
    apply bridgeAlgebra_conjugate_layer _ (by omega : 2 * n + 1 + 2 + 2 ≤ L) _ s separated t
    rw [centeredStart_next _ (by omega)]
    exact hq

theorem centeredBridgeAlgebra_conjugate_evenFlips (hq : Q ∈ centeredBridgeAlgebra L r)
    (even : Even L) (t : ℝ) :
    exp (t • evenFlips L) * Q * exp ((-t) • evenFlips L) ∈ centeredBridgeAlgebra L (r + 1) := by
  let s := Finset.univ.filter (fun j : Fin L => Even j.val)
  have sub (j : Fin L) (hj : j ∈ s) := (Finset.mem_filter.mp hj).2
  have sep := separated_of_same_parity even s fun p hp q hq => iff_of_true (sub p hp) (sub q hq)
  simpa only [evenFlips, s, Finset.sum_filter] using centeredBridgeAlgebra_conjugate_layer hq s sep t

theorem centeredBridgeAlgebra_conjugate_oddFlips (hq : Q ∈ centeredBridgeAlgebra L r)
    (even : Even L) (t : ℝ) :
    exp (t • oddFlips L) * Q * exp ((-t) • oddFlips L) ∈ centeredBridgeAlgebra L (r + 1) := by
  let s := Finset.univ.filter (fun j : Fin L => ¬Even j.val)
  have sub (j : Fin L) (hj : j ∈ s) := (Finset.mem_filter.mp hj).2
  have sep := separated_of_same_parity even s fun p hp q hq => iff_of_false (sub p hp) (sub q hq)
  simpa only [oddFlips, s, Finset.sum_filter, ite_not] using
    centeredBridgeAlgebra_conjugate_layer hq s sep t

end
end Lean4QIntegrability.Blockade
