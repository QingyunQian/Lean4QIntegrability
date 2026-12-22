module

public import Lean4QIntegrability.Core.Blockade.BridgeProjection

/-! # A single flip on the centered filtration -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath

variable {L m r : ℕ} {Q : Phys .periodic L}

private theorem bridgeAlgebra_flip_lie (i : Fin L) (room : m + 2 + 2 ≤ L)
    (hq : Q ∈ bridgeAlgebra (by omega : m + 2 ≤ L) (Chain.offset i 1)) (j : Fin L) :
    ⁅flip .periodic j, Q⁆ ∈ bridgeAlgebra room i := by
  have small : m + 2 ≤ L := by omega
  have member := bridgeAlgebra_mono room i hq
  rw [Ring.lie_def]
  by_cases onArc : ∃ k, Chain.shift (Chain.offset i 1) small k = j
  · obtain ⟨k, rfl⟩ := onArc
    have eq : Chain.shift (Chain.offset i 1) small k = Chain.offset i (k.val + 1) := by
      apply Fin.ext
      simp only [Chain.shift_apply, Chain.offset_val, Nat.mod_add_mod,
        Nat.add_right_comm i.val 1 k.val, Nat.add_assoc]
    rw [eq]
    have flipIn := bridgeAlgebra_flip_mem room i k
    exact (bridgeAlgebra room i).sub_mem ((bridgeAlgebra room i).mul_mem flipIn member)
      ((bridgeAlgebra room i).mul_mem member flipIn)
  rw [(bridgeAlgebra_commute_flip small _ hq j (not_exists.mp onArc)).eq, sub_self]
  exact (bridgeAlgebra room i).zero_mem

/-- The commutator with a single flip enlarges the radius by at most one. -/
theorem centeredBridgeAlgebra_flip_lie (hq : Q ∈ centeredBridgeAlgebra L r) (j : Fin L) :
    ⁅flip .periodic j, Q⁆ ∈ centeredBridgeAlgebra L (r + 1) := by
  by_cases full : L / 2 ≤ r + 1
  · rw [centeredBridgeAlgebra_terminal full]
    exact trivial
  cases r with
  | zero =>
    rw [centeredBridgeAlgebra_zero (by omega), StarSubalgebra.mem_bot] at hq
    obtain ⟨z, rfl⟩ := hq
    rw [Ring.lie_def, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
    exact (centeredBridgeAlgebra L (0 + 1)).zero_mem
  | succ n =>
    rw [centeredBridgeAlgebra_succ (by omega)] at hq ⊢
    apply bridgeAlgebra_flip_lie _ (by omega : 2 * n + 1 + 2 + 2 ≤ L) _ j
    rw [centeredStart_next _ (by omega)]
    exact hq

theorem hsLie_flip_banded (j : Fin L) :
    Banded (centeredBridgeBlocks L) 1 (hsLie (flip .periodic j)) :=
  hprojBlock_hsLie_banded_of_hermitian (centeredBridgeSpace_mono L) (L / 2) 1
    (flip_hermitian j) fun _ _ hq => centeredBridgeAlgebra_flip_lie hq j

/-- Both cyclic distances must exceed the radius, so the full-algebra
terminal case cannot occur. -/
theorem centeredBridgeAlgebra_commute_flip (hq : Q ∈ centeredBridgeAlgebra L r) (j : Fin L)
    (left : r < j.val) (right : r < L - j.val) : Commute Q (flip .periodic j) := by
  cases r with
  | zero =>
    rw [centeredBridgeAlgebra_zero (by omega), StarSubalgebra.mem_bot] at hq
    obtain ⟨z, rfl⟩ := hq
    exact Algebra.commutes z _
  | succ n =>
    rw [centeredBridgeAlgebra_succ (by omega)] at hq
    apply bridgeAlgebra_commute_flip _ _ hq j
    intro k eq
    have e := congrArg Fin.val eq
    simp only [Chain.shift_apply, centeredStart, Chain.offset_val, Nat.zero_add,
      Nat.mod_add_mod] at e
    by_cases small : L - (n + 1) + k.val < L
    · rw [Nat.mod_eq_of_lt small] at e
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
    omega

end Lean4QIntegrability.Blockade
