module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Three
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section

open Blockade

variable {L : ℕ} [NeZero L]

/-- The input has an excitation on the right and the output on the left,
with all other sites unchanged. -/
def Move (j : Fin L) (x y : Basis .periodic L) : Prop :=
  x.val j = 1 ∧ y.val j = 0 ∧ x.val (j + 1) = 0 ∧ y.val (j + 1) = 1 ∧
  ∀ i, j ≠ i → j + 1 ≠ i → x.val i = y.val i

instance (j : Fin L) (x y : Basis .periodic L) : Decidable (Move j x y) := by
  unfold Move
  infer_instance

theorem legal_next (x : Basis .periodic L) (j : Fin L) :
    x.val j = 0 ∨ x.val (j + 1) = 0 := by
  simpa only [offset_one] using x.property j (Finset.mem_univ _)

private theorem move_of_changes (h : 2 ≤ L) (j : Fin L) (x z y : Basis .periodic L)
    (hx : ChangesAt j x z) (hy : ChangesAt (j + 1) z y) : Move j x y := by
  have h₀ := legal_next x j
  have h₁ := legal_next z j
  have h₂ := legal_next y j
  have h₃ := hx.1 (j + 1) (next_ne h j).symm
  have h₄ := hy.1 j (next_ne h j)
  have h₅ := hx.2
  have h₆ := hy.2
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  exact fun i hi hj => (hx.1 i hi).trans (hy.1 i hj)

private def erase (j : Fin L) (x : Basis .periodic L) : Basis .periodic L := by
  refine ⟨fun i => if j = i then 0 else x.val i, ?_⟩
  intro i hi
  rcases x.property i hi with he | he
  · left
    simp [he]
  · right
    simp [he]

private theorem flip_product (h : 2 ≤ L) (j : Fin L) (x y : Basis .periodic L) :
    (Blockade.flip .periodic j * Blockade.flip .periodic (j + 1) : Phys .periodic L) x y =
      if Move j x y then 1 else 0 := by
  rw [Matrix.mul_apply]
  split
  · rename_i hm
    obtain ⟨hx, hy, hx', hy', ho⟩ := hm
    have h₁ : ChangesAt j x (erase j x) := by
      simp [ChangesAt, erase, hx]
      grind
    have h₂ : ChangesAt (j + 1) (erase j x) y := by
      constructor
      · intro i hi
        by_cases he : j = i
        · subst i
          simp [erase, hy]
        · simpa [erase, he] using ho i he hi
      · simp [erase, hx', hy', (next_ne h j).symm]
    rw [Finset.sum_eq_single_of_mem (erase j x) (Finset.mem_univ _)]
    · simp [flip_entry, h₁, h₂]
    · intro z _ hz
      have hn : ¬ ChangesAt j x z := by
        intro hg
        apply hz
        apply Subtype.ext
        funext i
        by_cases he : j = i
        · subst i
          have := hg.2
          change z.val j = (if j = j then 0 else x.val j)
          rw [ite_eq_left rfl]
          omega
        · exact (hg.1 i he).symm.trans (h₁.1 i he)
      simp [flip_entry, hn]
  · rename_i hm
    apply Finset.sum_eq_zero
    intro z _
    by_cases hx : ChangesAt j x z
    · have hn := mt (move_of_changes h j x z y hx) hm
      simp [flip_entry, hn]
    · simp [flip_entry, hx]

theorem hop_entry (h : 2 ≤ L) (j : Fin L) (x y : Basis .periodic L) :
    ⁅Blockade.flip .periodic j, Blockade.flip .periodic (j + 1)⁆ x y =
      (if Move j x y then 1 else 0) - (if Move j y x then 1 else 0) := by
  rw [Ring.lie_def, Matrix.sub_apply, flip_product h]
  have ht : (Blockade.flip .periodic j * Blockade.flip .periodic (j + 1) : Phys .periodic L).conjTranspose =
      Blockade.flip .periodic (j + 1) * Blockade.flip .periodic j := by
    rw [Matrix.conjTranspose_mul, (flip_hermitian _).eq, (flip_hermitian _).eq]
  rw [← ht, Matrix.conjTranspose_apply, flip_product h]
  split_ifs <;> simp

/-- The two-site operator i(XY − YX)/2 in the first test case. -/
def U : Density 2 :=
  (Complex.I / 2) • (Op.tensor ![Pauli.matrix .X, Pauli.matrix .Y] -
    Op.tensor ![Pauli.matrix .Y, Pauli.matrix .X])

private theorem u_local (x y : Bits 2) :
    U x y =
      (if x 0 = 1 ∧ y 0 = 0 ∧ x 1 = 0 ∧ y 1 = 1 then 1 else 0) -
      (if y 0 = 1 ∧ x 0 = 0 ∧ y 1 = 0 ∧ x 1 = 1 then 1 else 0) := by
  simp only [U, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Op.tensor_apply,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize x 0 = i, x 1 = j, y 0 = k, y 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Pauli.matrix] <;> ring_nf <;> simp [Complex.I_sq]

theorem hop_eq_U (h : 2 ≤ L) (j : Fin L) :
    ⁅Blockade.flip .periodic j, Blockade.flip .periodic (j + 1)⁆ =
      compress .periodic L (Op.embed (Chain.shift j h) U) := by
  apply Matrix.ext
  intro x y
  rw [hop_entry h, compress_apply, Op.embed_apply]
  simp only [u_local, Move, Fin.forall_fin_two, Chain.shift_apply, Fin.val_zero,
    Fin.val_one, Function.comp_apply, offset_zero, offset_one, and_imp]
  split_ifs <;> first | rfl | grind

theorem commutatorSum_eq_U (h : 6 ≤ L) :
    commutatorSum (show 3 ≤ L by omega) (Op.tensor ![P, Pauli.matrix .X, P]) =
      densitySum (show 2 ≤ L by omega) U := by
  rw [commutatorSum_pxp h]
  simp only [densitySum, Chain.translationSum, Boundary.starts, map_sum, hop_eq_U (show 2 ≤ L by omega)]

omit [NeZero L] in
/-- Padding a density on the right leaves the periodic sum unchanged. -/
theorem densitySum_pad {s r : ℕ} [NeZero r] (h : r ≤ L) (g : s ≤ r) (A : Density s) :
    densitySum h (Op.embed (Chain.shift (0 : Fin r) g) A) =
      densitySum (le_trans g h) A := by
  unfold densitySum Chain.translationSum
  congr 1
  apply Finset.sum_congr (show Boundary.periodic.starts L r = Boundary.periodic.starts L s by rfl)
  intro j _
  rw [Op.embed_embed]
  congr 1
  ext i
  simp [Chain.offset, Nat.mod_eq_of_lt (i.isLt.trans_le g)]

/-- The proposed correction cancels the uncorrected sum. -/
theorem proposed_cancels (h : 6 ≤ L) :
    commutatorSum (show 3 ≤ L by omega) (Op.tensor ![P, Pauli.matrix .X, P]) +
      densitySum (show 3 ≤ L by omega)
        (-Op.embed (Chain.shift (0 : Fin 3) (show 2 ≤ 3 by decide)) U) = 0 := by
  rw [commutatorSum_eq_U h, ← neg_one_smul ℂ, densitySum_smul,
    densitySum_pad, neg_one_smul, add_neg_cancel]

/-- No three-site density in the prescribed space can cancel both changed
bits of the proposed correction. -/
theorem proposed_not_mem :
    -Op.embed (Chain.shift (0 : Fin 3) (show 2 ≤ 3 by decide)) U ∉ densitySpace 3 := by
  intro hm
  have h := support_three hm (show 3 ≤ 3 by decide) 0
    (x := ![1, 0, 0]) (y := ![0, 1, 0])
  have hne : Op.embed (Chain.shift (0 : Fin 3) (show 3 ≤ 3 by decide))
      (-Op.embed (Chain.shift (0 : Fin 3) (show 2 ≤ 3 by decide)) U)
        ![1, 0, 0] ![0, 1, 0] ≠ 0 := by
    simp [Op.embed_apply, Fin.forall_fin_succ, Chain.offset, u_local]
  exact absurd (h hne 0 (by decide)) (by decide)

/-- The adjacent commutator in the first test acts as a directed exchange. -/
theorem pxp_adjacent (h : 3 ≤ L) (j : Fin L) :
    compress .periodic L
      ⁅Op.embed (Chain.shift j h) (Op.tensor ![P, Pauli.matrix .X, P]),
       Op.embed (Chain.shift (Chain.offset j 1) h) (Op.tensor ![P, Pauli.matrix .X, P])⁆ =
      compress .periodic L (Op.embed (Chain.shift (Chain.offset j 1) (show 2 ≤ L by omega)) U) := by
  rw [Ring.lie_def, compress_commutator (pxp_preserves h j) (pxp_preserves h _),
    pxp_compression, pxp_compression, ← Ring.lie_def, offset_one, hop_eq_U (by omega)]

theorem cancelled_in_range (h : 6 ≤ L) :
    InRange (show 3 ≤ L by omega)
      (commutatorSum (show 3 ≤ L by omega) (Op.tensor ![P, Pauli.matrix .X, P]) +
        densitySum (show 3 ≤ L by omega)
          (-Op.embed (Chain.shift (0 : Fin 3) (show 2 ≤ 3 by decide)) U)) := by
  rw [proposed_cancels h]
  exact ⟨0, Submodule.zero_mem _, by simp [densitySum, Chain.translationSum]⟩

end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
