module

public import Lean4QIntegrability.Core.Blockade.RingPatch
import Lean4QIntegrability.Core.Blockade.WordCoeff

/-! # Testing a translation sum on one finite ring

Both a transition and the change of a diagonal entry under one flip depend
on at most `2k` consecutive bits. Copying these bits and padding by zeros
transports the two tests between any two sufficiently large rings. The
vacuum fixes the remaining scalar term. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L N k : ℕ} {D : Op (Fin 2) (Fin k)}

namespace RingPatch

private def copy (hn : k + 1 ≤ N) (i : Fin L) (x : Basis .periodic L) :
    Basis .periodic N := by
  refine ⟨fun j => if j.val < k then x.val (Chain.offset i j.val) else 0, ?_⟩
  intro j _
  by_cases hj : j.val < k
  · have step : (Chain.offset j 1).val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    have turn : Chain.offset (Chain.offset i j.val) 1 = Chain.offset i (j.val + 1) := by
      apply Fin.ext
      simp [Nat.add_assoc]
    have adj := x.property (Chain.offset i j.val) (Finset.mem_univ _)
    rw [turn] at adj
    dsimp only
    rw [ite_eq_left hj, step]
    split
    · exact adj
    exact Or.inr rfl
  simp [hj]

variable [NeZero N]

private theorem at_zero (j : ℕ) (hj : j < N) : (Chain.offset (0 : Fin N) j).val = j := by
  simp [Nat.mod_eq_of_lt hj]

private theorem copied (hL : k ≤ L) (hn : k + 1 ≤ N) (i : Fin L)
    (x : Basis .periodic L) :
    (copy hn i x).val ∘ Chain.shift 0 (show k ≤ N by omega) = x.val ∘ Chain.shift i hL := by
  funext j
  have he := at_zero j.val (show j.val < N by omega)
  change (if (Chain.offset (0 : Fin N) j.val).val < k then
    x.val (Chain.offset i (Chain.offset (0 : Fin N) j.val).val) else 0) = _
  rw [he, ite_eq_left j.isLt]
  rfl

private theorem exterior (hn : k + 1 ≤ N) (i : Fin L) (x y : Basis .periodic L) :
    ∀ j, (∀ a, Chain.shift (0 : Fin N) (show k ≤ N by omega) a ≠ j) →
      (copy hn i x).val j = (copy hn i y).val j := by
  intro j outside
  have hj : ¬ j.val < k := fun lt =>
    outside ⟨j.val, lt⟩ (Fin.ext (at_zero _ j.isLt))
  simp [copy, hj]

private theorem off_zero (hl : 2 * k + 1 ≤ L) (hn : 2 * k + 1 ≤ N)
    (zero : ringSum (show k ≤ N by omega) D = 0) (x y : Basis .periodic L)
    (ne : x ≠ y) : ringSum (show k ≤ L by omega) D x y = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (mt Subtype.ext ne)
  obtain ⟨i, hi⟩ := pivot_start (k - 1) j
  subst j
  have h : 2 * k ≤ L := by omega
  rw [offDiagonal h i D x y hj]
  by_cases pos : k = 0
  · subst k
    simp [near]
  have change : (copy hn i x).val (Chain.offset 0 (k - 1)) ≠
      (copy hn i y).val (Chain.offset 0 (k - 1)) := by
    have he := at_zero (k - 1) (show k - 1 < N by omega)
    unfold copy
    dsimp only
    rw [he, ite_eq_left (by omega), ite_eq_left (by omega)]
    exact hj
  have entry := Matrix.ext_iff.mpr zero (copy hn i x) (copy hn i y)
  rw [offDiagonal (by omega) 0 D _ _ change, Op.embed_apply, ite_eq_left (exterior hn i x y),
    copied h, copied h, Matrix.zero_apply] at entry
  rw [Op.embed_apply]
  split
  · exact entry
  rfl

private theorem diagonal_step (hl : 2 * k + 1 ≤ L) (hn : 2 * k + 1 ≤ N)
    (zero : ringSum (show k ≤ N by omega) D = 0) (x y : Basis .periodic L) (j : Fin L)
    (same : ∀ a, j ≠ a → x.val a = y.val a) :
    ringSum (show k ≤ L by omega) D x x = ringSum (show k ≤ L by omega) D y y := by
  obtain ⟨i, hi⟩ := pivot_start (k - 1) j
  subst j
  have h : 2 * k ≤ L := by omega
  have agree (a : Fin N) (ne : Chain.offset 0 (k - 1) ≠ a) :
      (copy hn i x).val a = (copy hn i y).val a := by
    by_cases ha : a.val < 2 * k
    · dsimp only [copy]
      rw [ite_eq_left ha, ite_eq_left ha]
      apply same
      intro eq
      have idx := (Chain.shift i h).injective (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨a.val, ha⟩) eq
      have val : k - 1 = a.val := congrArg Fin.val idx
      exact ne (Fin.ext ((at_zero (k - 1) (by omega)).trans val))
    simp [copy, ha]
  have entry := diagonalDifference (show 2 * k ≤ N by omega) 0 D _ _ agree
  rw [zero, Matrix.zero_apply, Matrix.zero_apply, sub_self, copied h, copied h] at entry
  rw [← sub_eq_zero, diagonalDifference h i D x y same]
  exact entry.symm

private def empty (L : ℕ) : Basis .periodic L := ⟨fun _ => 0, fun _ _ => Or.inl rfl⟩

omit [NeZero N] in
private theorem vacuum_entry (h : k ≤ L) (D : Op (Fin 2) (Fin k)) :
    ringSum h D (empty L) (empty L) = (L : ℂ) * D (fun _ => 0) (fun _ => 0) := by
  simp [ringSum_apply, empty, Op.embed_apply, Function.comp_def]

private theorem diagonal_zero (hl : 2 * k + 1 ≤ L) (hn : 2 * k + 1 ≤ N)
    (zero : ringSum (show k ≤ N by omega) D = 0) (x : Basis .periodic L) :
    ringSum (show k ≤ L by omega) D x x = 0 := by
  have fits : k ≤ L := by omega
  have vacuum := vacuum_entry (show k ≤ N by omega) D
  rw [zero, Matrix.zero_apply] at vacuum
  have nz : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have fixed := (mul_eq_zero.mp vacuum.symm).resolve_left nz
  have clear (s : Finset (Fin L)) :
      ringSum fits D x x = ringSum fits D (eraseSites x s) (eraseSites x s) := by
    induction s using Finset.induction_on with
    | empty => rw [eraseSites_empty]
    | @insert j s _ ih =>
      refine ih.trans (diagonal_step hl hn zero _ _ j ?_)
      intro t ht
      simp [ht.symm]
  have done : eraseSites x Finset.univ = empty L := by
    apply Subtype.ext
    funext i
    simp [empty]
  rw [clear Finset.univ, done, vacuum_entry, fixed, mul_zero]

end RingPatch

/-- A compressed translation sum vanishing at one length vanishes at all
lengths of at least `2k+1`. No Hermiticity or symmetry of the local density
is required. -/
theorem ringSum_zero_iff (hl : 2 * k + 1 ≤ L) (hn : 2 * k + 1 ≤ N) (D : Op (Fin 2) (Fin k)) :
    ringSum (show k ≤ L by omega) D = 0 ↔ ringSum (show k ≤ N by omega) D = 0 := by
  suffices go : ∀ {M T : ℕ} (hm : 2 * k + 1 ≤ M) (ht : 2 * k + 1 ≤ T),
      ringSum (show k ≤ T by omega) D = 0 → ringSum (show k ≤ M by omega) D = 0 from
    ⟨go hn hl, go hl hn⟩
  intro M T hm ht zero
  have : NeZero T := ⟨by omega⟩
  apply Matrix.ext
  intro x y
  rw [Matrix.zero_apply]
  by_cases hxy : x = y
  · subst y
    exact RingPatch.diagonal_zero hm ht zero x
  exact RingPatch.off_zero hm ht zero x y hxy

/-- Equality of compressed sums, allowing densities of different widths,
is also independent of the sufficiently large test ring. -/
theorem ringSum_eq_iff {r : ℕ} (small : r ≤ k) (hl : 2 * k + 1 ≤ L)
    (hn : 2 * k + 1 ≤ N) (D : Op (Fin 2) (Fin k)) (E : Op (Fin 2) (Fin r)) :
    ringSum (show k ≤ L by omega) D = ringSum (show r ≤ L by omega) E ↔
    ringSum (show k ≤ N by omega) D = ringSum (show r ≤ N by omega) E := by
  have eq := ringSum_zero_iff hl hn (D - Op.embed (Fin.castLEEmb small) E)
  rwa [ringSum_sub, ringSum_sub, ringSum_pad, ringSum_pad, sub_eq_zero, sub_eq_zero] at eq

end
end Lean4QIntegrability.Blockade
