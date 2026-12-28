module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Hopping
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section

open Blockade

variable {L : ℕ} [NeZero L]

/-- A legal string with a single excitation. -/
def excitation (h : 2 ≤ L) (j : Fin L) : Basis .periodic L := by
  refine ⟨fun i => if j = i then 1 else 0, ?_⟩
  intro i _
  by_cases hi : j = i
  · subst i
    right
    simp [offset_one, (next_ne h j).symm]
  · left
    simp [hi]

theorem excitation_ne (h : 2 ≤ L) {i j : Fin L} (hij : i ≠ j) :
    (excitation h i).val i ≠ (excitation h j).val i := by
  simp [excitation, hij.symm]

theorem densitySum_three_entry (h : 3 ≤ L) {q : Density 3} (hq : q ∈ densitySpace 3)
    {i j : Fin L} (hij : i ≠ j) :
    densitySum h q (excitation (by omega) i) (excitation (by omega) j) = 0 := by
  by_contra he
  have hd : excitation (by omega) i ≠ excitation (by omega) j :=
    fun eq => excitation_ne _ hij (congrArg (fun x => x.val i) eq)
  obtain ⟨a, ha, _⟩ := densitySum_change hq h hd he
  have hai : a = i := of_not_not fun hn => excitation_ne _ hij (ha i hn)
  exact excitation_ne _ hij.symm (ha j (by rwa [hai])).symm

private theorem word_diagonal (h : 3 ≤ L) (j : Fin L) (v : Fin 2 → ℂ)
    {x y : Bits L} (hxy : x ≠ y) :
    Op.embed (Chain.shift j h) (Op.tensor ![P, Matrix.diagonal v, P]) x y = 0 := by
  by_contra ha
  have hm : Op.tensor ![P, Matrix.diagonal v, P] ∈ densitySpace 3 :=
    Submodule.subset_span (Or.inr ⟨_, rfl⟩)
  have hc : x (j + 1) ≠ y (j + 1) := by
    intro e
    apply hxy
    funext i
    by_cases hi : j + 1 = i
    · exact hi ▸ e
    · exact support_three hm h j ha i hi
  simp [Op.embed_apply, Fin.prod_univ_three, offset_one, hc] at ha

private theorem offdiag_three (h : 3 ≤ L) (j : Fin L) (a b c : ℝ)
    {x y : Bits L} (hxy : x ≠ y) :
    Op.embed (Chain.shift j h) (three a b c) x y =
      (b : ℂ) * Op.embed (Chain.shift j h) (Op.tensor ![P, Pauli.matrix .X, P]) x y := by
  have hp : Op.embed (Chain.shift j h) (Op.tensor ![P, P, P]) x y = 0 :=
    word_diagonal h j ![1, 0] hxy
  have hn : Op.embed (Chain.shift j h) (Op.tensor ![P, n, P]) x y = 0 :=
    word_diagonal h j ![0, 1] hxy
  simp [three, Op.embed_add, Op.embed_smul, Matrix.smul_apply, hp, hn]

private theorem flip_zero (h : 3 ≤ L) (j : Fin L)
    {x y : Bits L} (h₀ : x 0 ≠ y 0) (h₁ : x 1 ≠ y 1) :
    Op.embed (Chain.shift j h) (Op.tensor ![P, Pauli.matrix .X, P]) x y = 0 := by
  rw [embed_flip_entry]
  apply ite_eq_right
  intro hc
  have eq : j + 1 = 0 := of_not_not fun hn => h₀ (hc.1 0 hn)
  have ne : (0 : Fin L) ≠ 1 := by simpa using (next_ne (by omega) (0 : Fin L)).symm
  exact h₁ (hc.1 1 (by rwa [eq]))

private theorem pair_product (h : 3 ≤ L) (i j : Fin L) (a b c : ℝ)
    {x y : Bits L} (h₀ : x 0 ≠ y 0) (h₁ : x 1 ≠ y 1) :
    (Op.embed (Chain.shift i h) (three a b c) * Op.embed (Chain.shift j h)
        (three a b c) : Density L) x y =
      (b : ℂ) ^ 2 * (Op.embed (Chain.shift i h) (Op.tensor ![P, Pauli.matrix .X, P]) *
        Op.embed (Chain.shift j h) (Op.tensor ![P, Pauli.matrix .X, P]) : Density L) x y := by
  have hd : x ≠ y := fun e => h₀ (congrFun e 0)
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hl : x = z
  · subst z
    rw [offdiag_three h j a b c hd, flip_zero h j h₀ h₁]
    simp
  by_cases hr : z = y
  · subst z
    rw [offdiag_three h i a b c hd, flip_zero h i h₀ h₁]
    simp
  rw [offdiag_three h i a b c hl, offdiag_three h j a b c hr]
  ring

private theorem pxp_entry (h : 6 ≤ L) :
    commutatorSum (show 3 ≤ L by omega) (Op.tensor ![P, Pauli.matrix .X, P])
      (excitation (by omega) 0) (excitation (by omega) 1) = 1 := by
  have h₂ : 2 ≤ L := by omega
  have h₁ : (1 : Fin L) ≠ 0 := by simpa using next_ne h₂ (0 : Fin L)
  have hn := offset_ne (0 : Fin L) (a := 2) (b := 0) (by omega) (by omega) (by decide)
  rw [offset_zero, offset_two, zero_add] at hn
  have right (j : Fin L) : ¬ Move j (excitation h₂ 1) (excitation h₂ 0) := by
    intro hm
    have e₁ : 1 = j := by simpa [excitation] using hm.1
    have e₂ : 0 = j + 1 := by simpa [excitation] using hm.2.2.2.1
    exact hn (by rwa [← e₁, eq_comm] at e₂)
  rw [commutatorSum_pxp h, Matrix.sum_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · have left : Move 0 (excitation h₂ 0) (excitation h₂ 1) := by
      simp [Move, excitation, h₁, h₁.symm]
      grind
    rw [hop_entry h₂]
    simp [left, right]
  · intro j _ hj
    have notLeft : ¬ Move j (excitation h₂ 0) (excitation h₂ 1) := by
      intro hm
      exact hj (by simpa [excitation, eq_comm] using hm.1)
    simp [hop_entry h₂, notLeft, right]

/-- On this transition two flips are necessary. The diagonal terms cannot
contribute and the only two-flip path passes through the vacuum. -/
theorem three_entry (h : 6 ≤ L) (a b c : ℝ) :
    commutatorSum (show 3 ≤ L by omega) (three a b c)
      (excitation (by omega) 0) (excitation (by omega) 1) = (b : ℂ) ^ 2 := by
  have h₁ : (1 : Fin L) ≠ 0 := by simpa using next_ne (by omega) (0 : Fin L)
  have left := excitation_ne (show 2 ≤ L by omega) h₁.symm
  have right := (excitation_ne (show 2 ≤ L by omega) h₁).symm
  conv_rhs => rw [← mul_one ((b : ℂ) ^ 2), ← pxp_entry h]
  simp only [commutatorSum, Ring.lie_def, compress_apply, Matrix.sum_apply,
    Matrix.sub_apply, Finset.mul_sum, Finset.sum_mul, mul_sub,
    pair_product (show 3 ≤ L by omega) _ _ a b c left right]

/-- The second test case, for every allowed correction and every ring from six. -/
theorem corrected_three_entry (h : 6 ≤ L) (a b c : ℝ) (q : Density 3) (hq : q ∈ densitySpace 3) :
    (commutatorSum (show 3 ≤ L by omega) (three a b c) + densitySum (by omega) q :
      Phys .periodic L) (excitation (by omega) 0) (excitation (by omega) 1) = (b : ℂ) ^ 2 := by
  have h₁ : (0 : Fin L) ≠ 1 := by simpa using (next_ne (by omega) (0 : Fin L)).symm
  rw [Matrix.add_apply, three_entry h, densitySum_three_entry _ hq h₁, add_zero]
end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
