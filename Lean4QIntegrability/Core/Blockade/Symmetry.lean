module

public import Lean4QIntegrability.Core.Blockade.Flip
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary}

/-- Occupation of site j, with excitation bit 1. -/
def occupation (b : Boundary) (j : Fin L) : Phys b L :=
  Matrix.diagonal fun x => ((x.val j).val : ℂ)

def vacancy (b : Boundary) (j : Fin L) : Phys b L := 1 - occupation b j

theorem vacancy_eq_compress_emptyAt (j : Fin L) :
    vacancy b j = compress b L (emptyAt j) := by
  ext x y
  rw [vacancy, occupation, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
    compress_apply, emptyAt, Matrix.diagonal_apply]
  simp only [Subtype.val_inj]
  by_cases hx : x = y
  · generalize x.val j = a
    fin_cases a <;> simp [hx]
  · simp [hx]

def spinZ (b : Boundary) (j : Fin L) : Phys b L := 1 - 2 • occupation b j

def totalOccupation (b : Boundary) (L : ℕ) : Phys b L :=
  ∑ j : Fin L, occupation b j

/-- The diagonal of the total occupation, as a natural number. -/
def weight (x : Basis b L) : ℕ := ∑ j, (x.val j).val

theorem totalOccupation_eq_diagonal :
    totalOccupation b L = Matrix.diagonal (fun x : Basis b L => (weight x : ℂ)) := by
  ext x y
  by_cases h : x = y <;> simp [h, totalOccupation, occupation, weight, Matrix.sum_apply]

/-- Excitation parity on the physical space. -/
def chirality (b : Boundary) (L : ℕ) : Phys b L :=
  Matrix.diagonal fun x => (-1 : ℂ) ^ weight x

theorem chirality_sq : chirality b L * chirality b L = 1 := by
  ext x y
  by_cases h : x = y <;> simp [h, chirality, Matrix.one_apply,
    ← mul_pow]

private theorem weight_pair {j : Fin L} {x y : Basis b L} (h : ChangesAt j x y) :
    ∃ n : ℕ, weight x + weight y = n + n + 1 := by
  let s := Finset.univ.erase j
  refine ⟨∑ i ∈ s, (x.val i).val, ?_⟩
  have same : ∑ i ∈ s, (y.val i).val = ∑ i ∈ s, (x.val i).val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h.1 i (Ne.symm (Finset.mem_erase.mp hi).1)]
  have wx : weight x = (∑ i ∈ s, (x.val i).val) + (x.val j).val :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  have wy : weight y = (∑ i ∈ s, (y.val i).val) + (y.val j).val :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  rw [wx, wy, same]
  have := h.2
  omega

theorem chirality_flip (j : Fin L) :
    chirality b L * flip b j * chirality b L = -flip b j := by
  ext x y
  rw [chirality, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, flip_entry]
  by_cases h : ChangesAt j x y
  · obtain ⟨n, hn⟩ := weight_pair h
    rw [ite_eq_left h, mul_one, ← pow_add, hn, pow_succ, pow_add, ← mul_pow]
    simp
  · simp [h]

section Periodic
variable [NeZero L]

private theorem offset_one (j : Fin L) : Chain.offset j 1 = j + 1 := by
  apply Fin.ext
  change (j.val + 1) % L = (j.val + 1 % L) % L
  simp

private theorem edge (x : Basis .periodic L) (j : Fin L) :
    x.val j = 0 ∨ x.val (j + 1) = 0 := by
  simpa only [offset_one] using x.property j (Finset.mem_univ _)

/-- Pull back a legal word along the site shift j ↦ j + 1. -/
def shiftWord (L : ℕ) [NeZero L] : Equiv.Perm (Basis .periodic L) where
  toFun x := ⟨fun j => x.val (j + 1), fun i _ => by
    simpa only [offset_one] using edge x (i + 1)⟩
  invFun x := ⟨fun j => x.val (j - 1), fun i _ => by
    simpa [offset_one] using edge x (i - 1)⟩
  left_inv x := by apply Subtype.ext; funext j; change x.val (j - 1 + 1) = _; simp
  right_inv x := by apply Subtype.ext; funext j; change x.val (j + 1 - 1) = _; simp

/-- Pull back a legal word along reflection through site zero. -/
def reflectWord (L : ℕ) [NeZero L] : Equiv.Perm (Basis .periodic L) :=
  let r : Basis .periodic L → Basis .periodic L := fun x =>
    ⟨fun i => x.val (-i), fun i _ => by
      rw [offset_one]
      have he : -(i + 1) + 1 = -i := by abel
      simpa only [he] using (edge x (-(i + 1))).symm⟩
  have hr : Function.Involutive r := fun x => Subtype.ext (funext fun i => by
    change x.val (- -i) = _; simp)
  ⟨r, r, hr, hr⟩

/-- The matrix sends a ket to the word shifted right. Rows index outputs. -/
def translation (L : ℕ) [NeZero L] : Phys .periodic L := (shiftWord L).toPEquiv.toMatrix

def reflection (L : ℕ) [NeZero L] : Phys .periodic L := (reflectWord L).toPEquiv.toMatrix

omit [NeZero L] in
private theorem word_unitary (e : Equiv.Perm (Basis .periodic L)) :
    let U : Phys .periodic L := e.toPEquiv.toMatrix
    U * U.conjTranspose = 1 := by
  dsimp only
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, e.injective.eq_iff, Matrix.one_apply]
  by_cases h : x = y <;> simp [h, Ne.symm]

theorem translation_unitary :
    translation L * (translation L).conjTranspose = 1 :=
  word_unitary (shiftWord L)

theorem reflection_sq : reflection L * reflection L = 1 := by
  rw [reflection, PEquiv.toMatrix_toPEquiv_mul]
  ext x y
  have hr : reflectWord L (reflectWord L x) = x := (reflectWord L).left_inv x
  simp only [Matrix.submatrix_apply, id_eq, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, hr, Matrix.one_apply]

omit [NeZero L] in
private theorem flip_covariant (p : Equiv.Perm (Fin L)) (e : Equiv.Perm (Basis .periodic L))
    (he : ∀ x i, (e x).val i = x.val (p i)) (j : Fin L) :
    e.toPEquiv.toMatrix * flip .periodic j =
      flip .periodic (p j) * e.toPEquiv.toMatrix := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [Matrix.submatrix_apply, id, e.symm_apply_apply, flip_entry]
  have h : ChangesAt j (e x) (e z) ↔ ChangesAt (p j) x z := by
    simp only [ChangesAt, he]
    refine and_congr_left' ⟨fun g i hi => ?_, fun g i hi => g _ (p.injective.ne hi)⟩
    obtain ⟨k, rfl⟩ := p.surjective i
    exact g k (fun eq => hi (congrArg p eq))
  simp [h]

theorem translation_flip (j : Fin L) :
    translation L * flip .periodic j = flip .periodic (j + 1) * translation L :=
  flip_covariant (Equiv.addRight 1) (shiftWord L) (fun _ _ => rfl) j

theorem reflection_flip (j : Fin L) :
    reflection L * flip .periodic j = flip .periodic (-j) * reflection L :=
  flip_covariant (Equiv.neg _) (reflectWord L) (fun _ _ => rfl) j

theorem translation_pxp : Commute (translation L) (pxp .periodic L) := by
  unfold Commute SemiconjBy pxp
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [translation_flip]
  exact Equiv.sum_comp (Equiv.addRight 1) (fun j => flip .periodic j * translation L)

theorem reflection_pxp : Commute (reflection L) (pxp .periodic L) := by
  unfold Commute SemiconjBy pxp
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [reflection_flip]
  exact Equiv.sum_comp (Equiv.neg (Fin L)) (fun j => flip .periodic j * reflection L)

end Periodic

/-- A and B select the even and odd site labels, starting at site zero. -/
def evenFlips (L : ℕ) : Phys .periodic L :=
  ∑ j : Fin L, if Even j.val then flip .periodic j else 0

def oddFlips (L : ℕ) : Phys .periodic L :=
  ∑ j : Fin L, if Even j.val then 0 else flip .periodic j

theorem evenFlips_add_oddFlips : evenFlips L + oddFlips L = pxp .periodic L := by
  unfold evenFlips oddFlips pxp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp

private theorem next_even_iff [NeZero L] (h : Even L) (j : Fin L) :
    Even (j + 1).val ↔ ¬ Even j.val := by
  rw [← offset_one, Chain.offset_val, Nat.even_iff, Nat.even_iff]
  rw [Nat.even_iff] at h
  by_cases hj : j.val + 1 < L
  · rw [Nat.mod_eq_of_lt hj]; omega
  · rw [show j.val + 1 = L by omega, Nat.mod_self]; omega

private theorem sum_next [NeZero L] {M : Type} [AddCommMonoid M] (f : Fin L → M) :
    ∑ j, f (j + 1) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin L)) f

theorem translation_evenFlips [NeZero L] (h : Even L) :
    translation L * evenFlips L = oddFlips L * translation L := by
  unfold evenFlips oddFlips
  rw [← sum_next (fun j : Fin L => if Even j.val then 0 else flip .periodic j),
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : Even j.val
  · rw [ite_eq_left hj, ite_eq_right (fun hp => (next_even_iff h j).mp hp hj), translation_flip]
  · rw [ite_eq_right hj, ite_eq_left ((next_even_iff h j).mpr hj), mul_zero, zero_mul]

end
end Lean4QIntegrability.Blockade
