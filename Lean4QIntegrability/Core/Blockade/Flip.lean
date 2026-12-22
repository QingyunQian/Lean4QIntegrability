module

public import Lean4QIntegrability.Core.Blockade.Locality
public import Lean4QIntegrability.Core.Spin.Pauli
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary}

def singleX : Op (Fin 2) (Fin 1) :=
  Matrix.of fun x y => Pauli.matrix .X (x 0) (y 0)

/-- The unconstrained Pauli X at site j, in one-site block form. -/
def fullFlip (j : Fin L) : Op (Fin 2) (Fin L) :=
  Op.embed (Chain.shift j j.pos) singleX

/-- Compression enforces the blockade on the output as well as the input. -/
def flip (b : Boundary) (j : Fin L) : Phys b L :=
  compress b L (fullFlip j)

theorem flip_local (j : Fin L) : flip b j ∈ localSpace b L 1 := by
  have hj : j ∈ b.starts L 1 := by
    cases b <;> simp [Boundary.starts]
  exact ⟨_, Chain.embed_shift_mem_rangeLE j.pos le_rfl hj singleX, rfl⟩

theorem flip_hermitian (j : Fin L) : (flip b j).IsHermitian := by
  apply compress_hermitian
  rw [Matrix.IsHermitian, fullFlip, Op.embed_conjTranspose]
  have h : singleX.conjTranspose = singleX := by
    ext x y
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (x 0) (y 0))
      (Pauli.matrix_isHermitian .X).eq
  rw [h]

def ChangesAt (j : Fin L) (x y : Basis b L) : Prop :=
  (∀ i, j ≠ i → x.val i = y.val i) ∧ x.val j ≠ y.val j

instance (j : Fin L) (x y : Basis b L) : Decidable (ChangesAt j x y) := by
  unfold ChangesAt
  infer_instance

private theorem x_entry (s t : Fin 2) : Pauli.matrix .X s t = if s ≠ t then 1 else 0 := by
  fin_cases s <;> fin_cases t <;> simp [Pauli.matrix]

theorem fullFlip_entry (j : Fin L) (x y : Bits L) :
    fullFlip j x y = if (∀ i, j ≠ i → x i = y i) ∧ x j ≠ y j then 1 else 0 := by
  have hz : Chain.offset j 0 = j := Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
  simp only [fullFlip, Op.embed_apply, Fin.forall_fin_one, Chain.shift_apply, Fin.val_zero, hz,
    singleX, Matrix.of_apply, Function.comp_apply, x_entry, ite_and]

theorem flip_entry (j : Fin L) (x y : Basis b L) :
    flip b j x y = if ChangesAt j x y then 1 else 0 :=
  fullFlip_entry j x.val y.val

def pxp (b : Boundary) (L : ℕ) : Phys b L := ∑ j : Fin L, flip b j

theorem pxp_local : pxp b L ∈ localSpace b L 1 :=
  Submodule.sum_mem _ fun j _ => flip_local j

theorem pxp_hermitian : (pxp b L).IsHermitian := by
  simp only [Matrix.IsHermitian, pxp, Matrix.conjTranspose_sum, (flip_hermitian _).eq]

private theorem changes_symm {j : Fin L} {x y : Basis b L} (h : ChangesAt j x y) :
    ChangesAt j y x := ⟨fun i hi => (h.1 i hi).symm, Ne.symm h.2⟩

private theorem changes_unique {j : Fin L} {x y z : Basis b L}
    (h : ChangesAt j x y) (g : ChangesAt j x z) : y = z := by
  apply Subtype.ext
  funext i
  by_cases hi : j = i
  · subst i
    have hy := h.2
    have hz := g.2
    omega
  · exact (h.1 i hi).symm.trans (g.1 i hi)

/-- Only the legal source and target matter. The proof works on a ring or path. -/
theorem flip_cubic (j : Fin L) : flip b j * flip b j * flip b j = flip b j := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · by_cases h : ChangesAt j x y
    · rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
      · simp [flip_entry, h, changes_symm h]
      · intro z _ hz
        have hn : ¬ ChangesAt j x z := fun g => hz (changes_unique g h)
        simp [flip_entry, hn]
    · simp [flip_entry, h]
  · intro u _ hu
    suffices (flip b j * flip b j) x u = 0 by rw [this, zero_mul]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : ChangesAt j x z
    · have hn : ¬ ChangesAt j z u := fun g => hu (changes_unique g (changes_symm h))
      simp [flip_entry, hn]
    · simp [flip_entry, h]

theorem fullFlip_eq_site (j : Fin L) : fullFlip j = Op.site (Pauli.matrix .X) j := by
  ext x y
  rw [fullFlip_entry, Op.site, Op.tensor_apply]
  by_cases h : ∀ i, j ≠ i → x i = y i
  · rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
    · simp only [ite_and, x_entry, Function.update_self]
      rw [ite_eq_left h]
    · intro i _ hi
      simp [hi, h i (Ne.symm hi)]
  · obtain ⟨i, hi, he⟩ := not_forall.mp h |>.imp fun _ => not_imp.mp
    rw [ite_eq_right (fun hh => h hh.1)]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Ne.symm hi, he])

@[simp] theorem fullFlip_mul_self (j : Fin L) : fullFlip j * fullFlip j = 1 := by
  have e : singleX * singleX = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    have he : x = y ↔ x 0 = y 0 :=
      ⟨fun h => congrFun h 0, fun h => funext (Fin.forall_fin_one.mpr h)⟩
    let u : (Fin 1 → Fin 2) ≃ Fin 2 :=
      ⟨fun a => a 0, fun a _ => a, fun a => funext (Fin.forall_fin_one.mpr rfl), fun _ => rfl⟩
    rw [← u.symm.sum_comp, Fin.sum_univ_two, Matrix.one_apply]
    simp only [he, singleX, Matrix.of_apply, x_entry, u, Equiv.coe_fn_symm_mk]
    generalize x 0 = a, y 0 = d
    fin_cases a <;> fin_cases d <;> simp
  rw [fullFlip, ← Op.embed_mul, e, Op.embed_one]

/-- Full-space projection onto a vacancy at one site. -/
def emptyAt (j : Fin L) : Op (Fin 2) (Fin L) :=
  Matrix.diagonal fun x => if x j = 0 then 1 else 0

private theorem changes_vacant {j i : Fin L} {x y : Basis b L}
    (h : ChangesAt j x y) (hx : x.val i = 0 ∨ x.val j = 0)
    (hy : y.val i = 0 ∨ y.val j = 0) : x.val i = 0 ∧ y.val i = 0 := by
  have hne := h.2
  by_cases he : j = i
  · subst i
    exact ⟨hx.elim id id, hy.elim id id⟩
  · have hi := h.1 i he
    omega

/-- With periodic neighbours i, j, j+1, a legal flip is exactly the restriction
of the explicitly projected PXP term. -/
theorem flip_eq_pxp_term {i j : Fin L} (hij : Chain.offset i 1 = j) :
    flip .periodic j = compress .periodic L
      (emptyAt i * fullFlip j * emptyAt (Chain.offset j 1)) := by
  ext x y
  rw [flip_entry, compress_apply, emptyAt, emptyAt, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change _ = _ * flip .periodic j x y * _
  rw [flip_entry]
  by_cases h : ChangesAt j x y
  · have left (z : Basis .periodic L) : z.val i = 0 ∨ z.val j = 0 := by
      simpa only [hij] using z.property i (Finset.mem_univ _)
    have hl := (changes_vacant h (left x) (left y)).1
    have hr := (changes_vacant h (x.property j (Finset.mem_univ _)).symm
      (y.property j (Finset.mem_univ _)).symm).2
    simp [hl, hr]
  · simp [h]

/-- A neighbouring excitation blocks the physical flip. The full-space square
still acts as the identity, showing why compression is not multiplicative. -/
theorem blocked_square (j : Fin L) (x : Basis .periodic L)
    (hx : x.val (Chain.offset j 1) = 1) :
    (flip .periodic j * flip .periodic j) x x = 0 ∧
    compress .periodic L (fullFlip j * fullFlip j) x x = 1 := by
  constructor
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    have h : ¬ChangesAt j x y := by
      intro h
      have h0 := (changes_vacant h (x.property j (Finset.mem_univ _)).symm
        (y.property j (Finset.mem_univ _)).symm).1
      exact zero_ne_one (h0.symm.trans hx)
    rw [flip_entry, ite_eq_right h, zero_mul]
  · rw [fullFlip_mul_self, compress_one, Matrix.one_apply_eq]

theorem compress_not_multiplicative :
    let X := fullFlip (0 : Fin 6)
    compress .periodic 6 X * compress .periodic 6 X ≠ compress .periodic 6 (X * X) := by
  let x : Basis .periodic 6 := ⟨![0,1,0,0,0,0], by decide⟩
  obtain ⟨h0, h1⟩ := blocked_square 0 x (by decide +revert)
  intro X h
  exact zero_ne_one (h0.symm.trans ((congrArg (fun M : Phys .periodic 6 => M x x) h).trans h1))

private theorem fullFlip_commute {i j : Fin L} (hij : i ≠ j) :
    fullFlip i * fullFlip j = fullFlip j * fullFlip i := by
  rw [fullFlip_eq_site, fullFlip_eq_site, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext k
  by_cases h : k = i
  · subst k
    simp [hij]
  · simp [h]

/-- If no bond joins the two sites, any intermediate string between two legal
configurations is legal as well. Thus compression respects this product. -/
theorem flip_mul {i j : Fin L} (hne : i ≠ j) (hi : Chain.offset i 1 ≠ j)
    (hj : Chain.offset j 1 ≠ i) :
    flip b i * flip b j = compress b L (fullFlip i * fullFlip j) := by
  rw [flip, flip, compress_mul, projector_eq_diagonal]
  ext x z
  rw [compress_apply, compress_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.mul_diagonal, fullFlip_entry, fullFlip_entry]
  by_cases hx : (∀ k, i ≠ k → x.val k = y k) ∧ x.val i ≠ y i
  swap
  · rw [ite_eq_right hx, zero_mul]
  rw [ite_eq_left hx]
  by_cases hz : (∀ k, j ≠ k → y k = z.val k) ∧ y j ≠ z.val j
  swap
  · rw [ite_eq_right hz, mul_zero, mul_zero]
  rw [ite_eq_left hz]
  have hy : Legal b y := by
    intro k hk
    by_cases h : i = k ∨ i = Chain.offset k 1
    · have h₁ : j ≠ k := by
        rintro rfl
        exact h.elim hne (Ne.symm hj)
      have h₂ : j ≠ Chain.offset k 1 := by
        rintro rfl
        rcases h with rfl | h
        · exact hi rfl
        · exact hne h
      rw [hz.1 k h₁, hz.1 _ h₂]
      exact z.property k hk
    · rw [← hx.1 k (fun e => h (.inl e)), ← hx.1 _ (fun e => h (.inr e))]
      exact x.property k hk
  rw [ite_eq_left hy, mul_one]

/-- In particular all distinct flips on one sublattice of an even ring commute. -/
theorem flip_commute {i j : Fin L} (hne : i ≠ j) (hi : Chain.offset i 1 ≠ j)
    (hj : Chain.offset j 1 ≠ i) :
    Commute (flip b i) (flip b j) := by
  rw [commute_iff_eq, flip_mul hne hi hj, flip_mul (Ne.symm hne) hj hi, fullFlip_commute hne]

end
end Lean4QIntegrability.Blockade
