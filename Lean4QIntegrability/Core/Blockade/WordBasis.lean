module

public import Lean4QIntegrability.Core.Blockade.WordCoeff
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The compressed word basis

A word has a unit entry at its labels. Every other nonzero entry has strictly
larger support. Simultaneous erasure isolates each coefficient. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {b : Boundary} {L : ℕ} {U V X Y : Basis b L}

theorem word_ne_zero_iff (U V X Y : Basis b L) :
    word U V X Y ≠ 0 ↔ ∀ i, SiteMatch (U.val i) (V.val i) (X.val i) (Y.val i) := by
  rw [word_apply]
  split <;> simp_all

theorem wordSupport_subset_of_ne_zero (h : word U V X Y ≠ 0) :
    wordSupport U V ⊆ wordSupport X Y := by
  intro i hi
  rw [mem_wordSupport] at hi ⊢
  rcases (word_ne_zero_iff ..).mp h i with ⟨hu, hv, _⟩ | ⟨hu, hv⟩ <;> omega

theorem word_eq_of_support (h : word U V X Y ≠ 0)
    (bound : wordSupport X Y ⊆ wordSupport U V) : U = X ∧ V = Y := by
  have same (i : Fin L) : U.val i = X.val i ∧ V.val i = Y.val i := by
    have sub : i ∈ wordSupport X Y → i ∈ wordSupport U V := fun hi => bound hi
    simp only [mem_wordSupport] at sub
    rcases (word_ne_zero_iff ..).mp h i with ⟨hu, hv, _⟩ | ⟨hu, hv⟩ <;> omega
  exact ⟨Subtype.ext (funext fun i => (same i).1), Subtype.ext (funext fun i => (same i).2)⟩

private theorem match_zero (x y : Fin 2) : SiteMatch 0 0 x y ↔ x = y :=
  ⟨fun h => h.elim (fun a => a.2.2) (fun a => a.1.symm.trans a.2), fun e => Or.inl ⟨rfl, rfl, e⟩⟩

private theorem unused_word {i : Fin L} (hi : i ∉ wordSupport U V) (x y : Basis b L) :
    word U V x y =
      if x.val i = y.val i then word U V (eraseSites x {i}) (eraseSites y {i}) else 0 := by
  rw [mem_wordSupport] at hi
  have hu : U.val i = 0 := by omega
  have hv : V.val i = 0 := by omega
  by_cases eq : x.val i = y.val i
  · rw [ite_eq_left eq, word_apply, word_apply]
    congr 1
    apply propext
    apply forall_congr'
    intro j
    by_cases hj : j = i
    · subst j
      simp [hu, hv, match_zero, eq]
    · simp [hj]
  · rw [ite_eq_right eq, word_apply, ite_eq_right]
    intro h
    exact eq (by simpa only [hu, hv, match_zero] using h i)

/-- The common-site finite difference is dual to the compressed tensor words. -/
@[simp] theorem wordCoeff_word (U V X Y : Basis b L) :
    wordCoeff U V (word X Y) = if (U, V) = (X, Y) then 1 else 0 := by
  by_cases sub : wordSupport U V ⊆ wordSupport X Y
  · rw [wordCoeff_apply, Finset.sum_eq_single ∅]
    · simp only [Finset.card_empty, pow_zero, one_mul, eraseSites_empty]
      split
      · rename_i eq
        cases eq
        exact word_apply_self _ _
      · rename_i ne
        by_contra h
        obtain ⟨rfl, rfl⟩ := word_eq_of_support h sub
        exact ne rfl
    · intro s hs ne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      have common := mem_commonSites.mp (Finset.mem_powerset.mp hs hi)
      have active := sub (mem_wordSupport.mpr (Or.inl common.1))
      suffices word X Y (eraseSites U s) (eraseSites V s) = 0 by rw [this, mul_zero]
      by_contra h
      have bad := wordSupport_subset_of_ne_zero h active
      simp [hi] at bad
    · simp
  · obtain ⟨i, hi, hxy⟩ := Finset.not_subset.mp sub
    have ne : (U, V) ≠ (X, Y) := by
      rintro ⟨⟩
      exact hxy hi
    rw [ite_eq_right ne]
    exact wordCoeff_eq_zero_of_unused hi (unused_word hxy)

/-- Extract one coefficient of an arbitrary word expansion. -/
theorem wordCoeff_sum (U V : Basis b L) (c : Basis b L × Basis b L → ℂ) :
    wordCoeff U V (∑ p, c p • word p.1 p.2) = c (U, V) := by
  simp only [map_sum, map_smul, wordCoeff_word, Prod.mk.eta, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem word_linearIndependent (b : Boundary) (L : ℕ) :
    LinearIndependent ℂ (fun p : Basis b L × Basis b L => word p.1 p.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h p
  rw [← wordCoeff_sum p.1 p.2 c, h, map_zero]

/-- All pairs of legal output and input labels, including the empty pair. -/
def wordBasis (b : Boundary) (L : ℕ) : Module.Basis (Basis b L × Basis b L) ℂ (Phys b L) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (word_linearIndependent b L)
    (by simp [Phys, Module.finrank_matrix])

@[simp] theorem wordBasis_apply (p : Basis b L × Basis b L) :
    wordBasis b L p = word p.1 p.2 := by
  rw [wordBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem wordBasis_repr (A : Phys b L) (U V : Basis b L) :
    (wordBasis b L).repr A (U, V) = wordCoeff U V A := by
  have expansion := (wordBasis b L).sum_repr A
  simp only [wordBasis_apply] at expansion
  exact (wordCoeff_sum U V ((wordBasis b L).repr A)).symm.trans
    (congrArg (wordCoeff U V) expansion)

theorem sum_wordCoeff_word (A : Phys b L) :
    (∑ p : Basis b L × Basis b L, wordCoeff p.1 p.2 A • word p.1 p.2) = A := by
  have coord (p : Basis b L × Basis b L) :
      (wordBasis b L).repr A p = wordCoeff p.1 p.2 A := wordBasis_repr A p.1 p.2
  simpa only [coord, wordBasis_apply] using (wordBasis b L).sum_repr A

theorem wordCoeff_ext {A C : Phys b L} (h : ∀ U V, wordCoeff U V A = wordCoeff U V C) :
    A = C := by
  calc
    A = _ := (sum_wordCoeff_word A).symm
    _ = C := by simp_rw [h]; exact sum_wordCoeff_word C

end
end Lean4QIntegrability.Blockade
