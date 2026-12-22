module

public import Lean4QIntegrability.Core.Blockade.Commutator
public import Lean4QIntegrability.Core.Blockade.LocalityAdapter
public import Lean4QIntegrability.Core.Blockade.Symmetry
import Lean4QIntegrability.Core.Blockade.WordFlip
import Lean4QIntegrability.Core.Blockade.WordInterval
import Lean4QIntegrability.Core.Blockade.WordOccupation
import Lean4QIntegrability.Core.Blockade.WordPairAction
import Mathlib.Tactic.Ring

/-! # Sharpness of the compressed commutator bound

The commutator of raising and lowering at a single site detects the
joint occupation of its two neighbours. Even though the factors both
have range one, their commutator has exact range three. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Function

variable {b : Boundary} {L : ℕ}

/-- A compressed flip with occupied output at the selected site. -/
def raising (b : Boundary) (i : Fin L) : Phys b L :=
  occupation b i * flip b i

/-- A compressed flip with occupied input at the selected site. -/
def lowering (b : Boundary) (i : Fin L) : Phys b L :=
  flip b i * occupation b i

theorem raising_add_lowering (i : Fin L) : raising b i + lowering b i = flip b i := by
  ext x y
  rw [raising, lowering, occupation, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    flip_entry]
  split
  · rename_i h
    have ne := h.2
    rcases (by omega : x.val i = 0 ∧ y.val i = 1 ∨ x.val i = 1 ∧ y.val i = 0) with
      ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e']
  simp

theorem lowering_local (i : Fin L) : lowering b i ∈ localSpace b L 1 := by
  let A : Op (Fin 2) (Fin 1) :=
    Matrix.of fun x y => if x 0 ≠ y 0 then ((y 0).val : ℂ) else 0
  have hi : i ∈ b.starts L 1 := by cases b <;> simp [Boundary.starts]
  refine ⟨_, Chain.embed_shift_mem_rangeLE i.pos le_rfl hi A, ?_⟩
  have e : Chain.offset i 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  ext x y
  rw [compress_apply, Op.embed_apply, lowering, occupation, Matrix.mul_diagonal, flip_entry]
  simp only [A, Matrix.of_apply, Function.comp_apply, Chain.shift_apply, Fin.val_zero, e,
    Fin.forall_fin_one, ChangesAt, ite_and]
  split_ifs <;> simp_all

theorem raising_local (i : Fin L) : raising b i ∈ localSpace b L 1 := by
  rw [eq_sub_of_add_eq (raising_add_lowering i)]
  exact Submodule.sub_mem _ (flip_local _) (lowering_local _)

private theorem vacancy_diag (j : Fin L) :
    vacancy b j = Matrix.diagonal (fun x => if x.val j = 0 then (1 : ℂ) else 0) := by
  ext x y
  rw [vacancy_eq_compress_emptyAt, emptyAt, compress_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  simp [Subtype.val_inj]

section Ring

variable [NeZero L]

private theorem offset_step (j : Fin L) : Chain.offset j 1 = j + 1 := by
  apply Fin.ext
  change (j.val + 1) % L = (j.val + 1 % L) % L
  simp

private theorem step_ne (hL : 2 ≤ L) (i : Fin L) : i + 1 ≠ i := by
  have z : Chain.offset i 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  exact fun h => (by decide : (1 : Fin 2) ≠ 0) ((Chain.shift i hL).injective
    ((offset_step i).trans (h.trans z.symm)))

private theorem can_flip (hL : 2 ≤ L) (i : Fin L) (x : Basis .periodic L) :
    vacantNeighbors i x.val ↔ ∃ y : Basis .periodic L, ChangesAt i x y := by
  have left : i - 1 ≠ i := by
    have ne := step_ne hL (i - 1)
    rwa [sub_add_cancel, ne_comm] at ne
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a : Fin 2, x.val i ≠ a := by
      by_cases e : x.val i = 0
      · exact ⟨1, by omega⟩
      exact ⟨0, e⟩
    have legal : Legal .periodic (update x.val i a) := by
      intro j hj
      rw [offset_step]
      by_cases e : j = i
      · subst j
        exact Or.inr (by rw [update_of_ne (step_ne hL _), h.2])
      by_cases f : j + 1 = i
      · exact Or.inl (by rw [update_of_ne e, eq_sub_iff_add_eq.mpr f, h.1])
      rw [update_of_ne e, update_of_ne f, ← offset_step]
      exact x.property j hj
    refine ⟨⟨_, legal⟩, fun j hj => (update_of_ne (Ne.symm hj) a x.val).symm, ?_⟩
    simpa using ha
  rintro ⟨y, h⟩
  by_cases e : x.val i = 1
  · exact x.property.vacantNeighbors e
  have ne := h.2
  have hy := y.property.vacantNeighbors (show y.val i = 1 by omega)
  exact ⟨(h.1 _ left.symm).trans hy.1, (h.1 _ (step_ne hL _).symm).trans hy.2⟩

/-- Raising after lowering tests occupancy. Lowering after raising tests
vacancy at all three sites. -/
theorem raising_lowering_lie (hL : 2 ≤ L) (i : Fin L) :
    ⁅raising .periodic i, lowering .periodic i⁆ =
      (2 : ℂ) • occupation .periodic i -
        vacancy .periodic (i - 1) * vacancy .periodic (i + 1) := by
  have swap : ⁅raising .periodic i, lowering .periodic i⁆ =
      ⁅raising .periodic i, flip .periodic i⁆ := by
    rw [← raising_add_lowering i]
    simp [Ring.lie_def, mul_add, add_mul]
  rw [swap, Ring.lie_def, raising, Matrix.mul_assoc]
  ext x y
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, vacancy_diag, vacancy_diag,
    Matrix.diagonal_mul, Matrix.diagonal_apply, occupation, Matrix.diagonal_mul,
    Matrix.diagonal_apply]
  by_cases free : vacantNeighbors i x.val
  · obtain ⟨z, hz⟩ := (can_flip hL i x).mp free
    have rev : ChangesAt i z x := ⟨fun j hj => (hz.1 j hj).symm, Ne.symm hz.2⟩
    have back := flip_mul_entry 1 y rev
    rw [mul_one, Matrix.one_apply] at back
    rw [flip_mul_entry _ _ hz, flip_mul_entry _ _ hz, Matrix.diagonal_mul, back]
    have ne := hz.2
    rcases (by omega : x.val i = 0 ∧ z.val i = 1 ∨ x.val i = 1 ∧ z.val i = 0) with
      ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [free.1, free.2, h, h']
    split <;> ring
  · have none : ∀ z, ¬ChangesAt i x z := not_exists.mp ((can_flip hL i x).not.mp free)
    have block (Q : Phys .periodic L) : (flip .periodic i * Q) x y = 0 := by
      simp [Matrix.mul_apply, flip_entry, none]
    have xi : x.val i = 0 := by
      have e : x.val i ≠ 1 := fun h => free (x.property.vacantNeighbors h)
      omega
    rw [block, block]
    by_cases e : x.val (i - 1) = 0
    · have e' : x.val (i + 1) ≠ 0 := fun h => free ⟨e, h⟩
      simp [xi, e, e']
    · simp [xi, e]

private theorem offset_step_step (a : Fin L) : Chain.offset a 2 = a + 1 + 1 := by
  rw [← offset_step, ← offset_step]
  exact Fin.ext (by simp only [Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc])

end Ring

/- The legal word occupying the endpoints of three sites has coefficient
one in their joint occupancy projector. No two-site sum can have that
coefficient, including a sum over intervals crossing the seam. -/
private theorem pair_not_two (hL : 4 ≤ L) (a : Fin L) :
    occupation .periodic a * occupation .periodic (Chain.offset a 2) ∉ localSpace .periodic L 2 := by
  let zero : Bits L := fun _ => 0
  let z : Basis .periodic L := ⟨zero, fun _ _ => Or.inl rfl⟩
  have hI : atom .periodic zero zero = 1 :=
    word_eq_one_of_support_eq_empty (U := z) (V := z) (by ext j; simp [z, zero])
  have occ (j : Fin L) : occupation .periodic j =
      atom .periodic (update zero j 1) (update zero j 1) := by
    have eq := occupation_mul_atom (b := .periodic) j zero zero
    rw [hI, mul_one] at eq
    simpa [zero] using eq
  have z0 : Chain.offset a 0 = a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  have sep (p q : Fin 4) (ne : p ≠ q) : Chain.offset a p.val ≠ Chain.offset a q.val :=
    fun he => ne ((Chain.shift a hL).injective he)
  have away : a ≠ Chain.offset a 2 := fun he => sep 0 2 (by decide) (z0.trans he)
  let u : Bits L := update (update zero (Chain.offset a 2) 1) a 1
  have prod : occupation .periodic a * occupation .periodic (Chain.offset a 2) =
      atom .periodic u u := by
    rw [occ (Chain.offset a 2), occupation_mul_atom]
    simp [zero, u, away]
  have legal : Legal .periodic u := by
    intro j _
    by_cases h : u j = 1
    · right
      by_cases fj : j = a
      · subst j
        have f1 : Chain.offset a 1 ≠ a := fun he => sep 1 0 (by decide) (he.trans z0.symm)
        have f2 : Chain.offset a 1 ≠ Chain.offset a 2 := sep 1 2 (by decide)
        simp [u, zero, f1, f2]
      have gj : j = Chain.offset a 2 := by
        by_contra no
        simp [u, zero, fj, no] at h
      subst j
      have f1 : Chain.offset a 3 ≠ a := fun he => sep 3 0 (by decide) (he.trans z0.symm)
      have f2 : Chain.offset a 3 ≠ Chain.offset a 2 := sep 3 2 (by decide)
      have step : Chain.offset (Chain.offset a 2) 1 = Chain.offset a 3 :=
        Fin.ext (by simp only [Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc])
      simp [step, u, zero, f1, f2]
    · left
      omega
  intro bound
  have e := atomCoeff_eq_zero_of_far (d := 2) (j := a) (u := u) (v := u)
    bound (by simp [u]) (by simp [u, away.symm]) le_rfl hL
  rw [prod, atomCoeff_of_legal legal legal] at e
  let U : Basis .periodic L := ⟨u, legal⟩
  change wordCoeff U U (word U U) = 0 at e
  simp at e

/-- The extra site in `lie_mem_localSpace` is needed already at k = r = 1.
Four sites suffice to keep the two neighbours out of a common two-site
interval in both cyclic directions. -/
theorem raising_lowering_exactRange (hL : 4 ≤ L) (i : Fin L) :
    (locality .periodic L).ExactRange ⁅raising .periodic i, lowering .periodic i⁆ 3 := by
  let : NeZero L := ⟨by omega⟩
  refine ⟨by decide, lie_mem_localSpace (k := 1) (r := 1) (raising_local i)
    (lowering_local i), ?_⟩
  intro h
  rw [locality_space, raising_lowering_lie (by omega)] at h
  have occ (j : Fin L) : occupation .periodic j ∈ localSpace .periodic L 2 :=
    localSpace_mono (by decide : 1 ≤ 2) (occupation_local j)
  have prod := Submodule.sub_mem _ (Submodule.smul_mem _ (2 : ℂ) (occ i)) h
  rw [sub_sub_cancel, vacancy, vacancy, sub_mul, one_mul, mul_sub, mul_one] at prod
  have diff := Submodule.sub_mem _ (Submodule.sub_mem _ one_mem_localSpace (occ (i + 1))) prod
  rw [sub_sub_cancel] at diff
  have pair := Submodule.sub_mem _ (occ (i - 1)) diff
  rw [sub_sub_cancel] at pair
  exact pair_not_two hL (i - 1) (by rw [offset_step_step, sub_add_cancel]; exact pair)

theorem raising_exactRange (hL : 4 ≤ L) (i : Fin L) :
    (locality .periodic L).ExactRange (raising .periodic i) 1 := by
  refine ⟨le_rfl, raising_local i, fun p => (raising_lowering_exactRange hL i).2.2 ?_⟩
  exact lie_mem_localSpace (k := 0) (r := 1) p (lowering_local i)

theorem lowering_exactRange (hL : 4 ≤ L) (i : Fin L) :
    (locality .periodic L).ExactRange (lowering .periodic i) 1 := by
  refine ⟨le_rfl, lowering_local i, fun q => (raising_lowering_exactRange hL i).2.2 ?_⟩
  exact lie_mem_localSpace (k := 1) (r := 0) (raising_local i) q

/-- There is no uniform additive bound k + r for physical commutators on
a blockade ring of length at least four. -/
theorem not_lie_mem_localSpace_add (hL : 4 ≤ L) :
    ¬ ∀ (k r : ℕ) (P Q : Phys .periodic L), P ∈ localSpace .periodic L k →
      Q ∈ localSpace .periodic L r → ⁅P, Q⁆ ∈ localSpace .periodic L (k + r) := by
  let : NeZero L := ⟨by omega⟩
  intro bound
  exact (raising_lowering_exactRange hL 0).2.2
    (bound 1 1 _ _ (raising_local 0) (lowering_local 0))

end
end Lean4QIntegrability.Blockade
