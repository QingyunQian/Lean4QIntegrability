module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Three
import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Four
import Lean4QIntegrability.Core.Lattice.Tensor
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Adjacent commutators of the three-site density. The four-site source
splits into a diagonal difference and a difference of guarded flips. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition

open Lean4QIntegrability.ConstrainedReshetikhinCondition
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (lie_sum_adjacent_eq)
open Blockade

noncomputable section

private abbrev Site := Matrix (Fin 2) (Fin 2) ℂ

private def middle (v a c : ℝ) : Site := !![(v : ℂ), a; a, c]

private def guarded (M : Site) : Density 3 := Op.tensor ![P, M, P]

private theorem three_eq (v a c : ℝ) : three v a c = guarded (middle v a c) := by
  ext x y
  simp only [three, guarded, Matrix.add_apply, Matrix.smul_apply, Op.tensor_apply,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
  generalize x 1 = i
  generalize y 1 = j
  fin_cases i <;> fin_cases j <;> simp [middle, P, n, Pauli.matrix] <;> ring

private def word (A B C D : Site) : Density 4 := Op.tensor ![A, B, C, D]

private abbrev win (A B : Site) : Density 4 := word P A B P

private theorem P_squared : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

private theorem word_mul (A B C D E F G H : Site) :
    word A B C D * word E F G H = word (A * E) (B * F) (C * G) (D * H) := by
  rw [word, word, Op.tensor_mul, word]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem win_apply (A B : Site) (x y : Bits 4) : win A B x y =
    P (x 0) (y 0) * A (x 1) (y 1) * B (x 2) (y 2) * P (x 3) (y 3) := by
  simp [win, word, Fin.prod_univ_four]

private def eta (v a c : ℝ) : ℂ := (a : ℂ) * (v * ((c : ℂ) - 2 * v) - (a : ℂ) ^ 2)

private def theta (v a : ℝ) : ℂ := 2 * (a : ℂ) ^ 2 * v

/-- The four-site double commutator before imposing the blockade. -/
private theorem window_source (v a c : ℝ) :
    let A := word P (middle v a c) P 1
    let B := word 1 P (middle v a c) P
    ⁅A + B, ⁅A, B⁆⁆ =
      eta v a c • (win (Pauli.matrix .X) P - win P (Pauli.matrix .X)) +
      theta v a • (win P n - win n P) := by
  dsimp only
  simp only [Ring.lie_def, mul_sub, sub_mul, add_mul, mul_add, word_mul, P_squared, one_mul, mul_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, win_apply,
    Matrix.mul_apply, Fin.sum_univ_two]
  generalize x 1 = i
  generalize x 2 = j
  generalize y 1 = k
  generalize y 2 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [eta, theta, middle, n, P, Pauli.matrix] <;> ring

variable {L : ℕ} [NeZero L]

private theorem guard_preserves (h : 3 ≤ L) (M : Site) (j : Fin L) :
    Preserves .periodic (Op.embed (Chain.shift j h) (guarded M)) := by
  rw [preserves_iff]
  intro x y hx hy
  by_contra hn
  have mem : guarded M ∈ densitySpace 3 := Submodule.subset_span (Or.inr ⟨M, rfl⟩)
  have off := support_three mem h j hn
  simp only [Op.embed_apply, guarded, Op.tensor_apply, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
    Chain.shift_apply, Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
    offset_zero, offset_one, offset_two, P_entry] at hn
  have left : x j = 0 := by
    by_contra bad
    simp [bad] at hn
  have right : x (j + 1 + 1) = 0 := by
    by_contra bad
    simp [P_entry, bad] at hn
  apply hx
  intro i hi
  rw [offset_one]
  by_cases hm : i = j + 1
  · exact Or.inr (hm.symm ▸ right)
  by_cases ht : i + 1 = j + 1
  · exact Or.inl ((add_right_cancel ht).symm ▸ left)
  rw [off i (Ne.symm hm), off (i + 1) (Ne.symm ht), ← offset_one]
  exact hy i hi

omit [NeZero L] in
private theorem sum_preserves (f : Fin L → Density L) (h : ∀ j, Preserves .periodic (f j)) :
    Preserves .periodic (∑ j, f j) := by
  simp only [preserves_iff, Matrix.sum_apply] at *
  exact fun x y hx hy => Finset.sum_eq_zero fun j _ => h j x y hx hy

omit [NeZero L] in
private theorem lie_preserves {A B : Density L} (ha : Preserves .periodic A)
    (hb : Preserves .periodic B) : Preserves .periodic ⁅A, B⁆ := by
  rw [preserves_iff] at *
  intro x y hx hy
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : Legal .periodic z
  · simp [ha x z hx hz, hb x z hx hz]
  · simp [ha z y hz hy, hb z y hz hy]

private def localTerm (h : 3 ≤ L) (M : Site) (j : Fin L) : Density L :=
  Op.embed (Chain.shift j h) (guarded M)

/-- Centers at distance two may share a guard but still commute. -/
private theorem far (h : 3 ≤ L) (M : Site) (i j : Fin L) (before : i + 1 ≠ j)
    (after : i ≠ j + 1) : ⁅localTerm h M i, localTerm h M j⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]
  apply Op.embed_tensor_commute
  intro a b e
  fin_cases a <;> fin_cases b <;> try exact Commute.refl _
  all_goals
    exfalso
    first
    | exact before (by simpa [offset_one, offset_two] using e)
    | exact after (by simpa [offset_one, offset_two] using e)

private theorem step_two (h : 6 ≤ L) (j : Fin L) : j + 1 + 1 ≠ j := by
  rw [← offset_two]
  exact fun e => offset_ne j (by omega : 2 < L) (by omega : 0 < L) (by decide)
    (e.trans (offset_zero j).symm)

private theorem step_three (h : 6 ≤ L) (j : Fin L) : j + 1 + 1 + 1 ≠ j := by
  rw [← offset_two j, ← offset_succ]
  exact fun e => offset_ne j (by omega : 3 < L) (by omega : 0 < L) (by decide)
    (e.trans (offset_zero j).symm)

attribute [local instance] LieRing.ofAssociativeRing

private theorem adjacent (h : 6 ≤ L) (M : Site) :
    let t := localTerm (show 3 ≤ L by omega) M
    commutatorSum (show 3 ≤ L by omega) (guarded M) =
      compress .periodic L (∑ j, ⁅t j, t (j + 1)⁆) := by
  intro t
  apply congrArg (compress .periodic L)
  apply Finset.sum_congr rfl
  intro j _
  change ⁅t j, ∑ i : Fin 2, t (Chain.offset j (i.val + 1))⁆ = _
  rw [Fin.sum_univ_two]
  have hc : ⁅t j, t (j + 1 + 1)⁆ = 0 :=
    far _ _ _ _ (next_ne (by omega) (j + 1)).symm (step_three h j).symm
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, show 1 + 1 = 2 from rfl,
    offset_one, offset_two, lie_add, hc, add_zero]

/-- Jacobi cancels the contributions from the two outer neighbors. -/
private theorem reduction (h : 6 ≤ L) (M : Site) :
    let t := localTerm (show 3 ≤ L by omega) M
    ⁅densitySum (show 3 ≤ L by omega) (guarded M), commutatorSum (by omega) (guarded M)⁆ =
      compress .periodic L (∑ j, ⁅t j + t (j + 1), ⁅t j, t (j + 1)⁆⁆) := by
  intro t
  have hp : ∀ j, Preserves .periodic (t j) := guard_preserves _ _
  have hc : Preserves .periodic (∑ j, ⁅t j, t (j + 1)⁆) :=
    sum_preserves _ fun j => lie_preserves (hp j) (hp (j + 1))
  rw [adjacent h]
  change ⁅compress .periodic L (∑ j, t j), compress .periodic L (∑ j, ⁅t j, t (j + 1)⁆)⁆ = _
  rw [Ring.lie_def, ← compress_commutator (sum_preserves t hp) hc]
  apply congrArg (compress .periodic L)
  exact lie_sum_adjacent_eq (Equiv.addRight (1 : Fin L)) t (next_ne (by omega))
    (step_two h) (step_three h) (fun j l _ hl hj => far _ _ l j hl hj)

omit [NeZero L] in
private theorem place_left (h : 4 ≤ L) (j : Fin L) (M : Site) :
    Op.embed (Chain.shift j h) (word P M P 1) =
      localTerm (show 3 ≤ L by omega) M j := by
  have eq : word P M P 1 = Op.embed (Chain.shift (0 : Fin 4) (show 3 ≤ 4 by decide))
      (guarded M) := by
    ext x y
    simp [word, guarded, Op.embed_apply, Fin.prod_univ_four, Fin.prod_univ_three,
      Fin.forall_fin_succ, Chain.offset, Matrix.one_apply, mul_ite]
  rw [eq, Op.embed_embed, localTerm]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem place_right (h : 4 ≤ L) (j : Fin L) (M : Site) :
    Op.embed (Chain.shift j h) (word 1 P M P) =
      localTerm (show 3 ≤ L by omega) M (j + 1) := by
  have eq : word 1 P M P = Op.embed (Chain.shift (1 : Fin 4) (show 3 ≤ 4 by decide))
      (guarded M) := by
    ext x y
    simp [word, guarded, Op.embed_apply, Fin.prod_univ_four, Fin.prod_univ_three,
      Fin.forall_fin_succ, Chain.offset, Matrix.one_apply, ite_mul]
  rw [eq, Op.embed_embed, localTerm]
  congr 1
  ext i
  fin_cases i <;> simp [offset_succ]

omit [NeZero L] in
private theorem embed_bracket (h : 4 ≤ L) (j : Fin L) (A B : Density 4) :
    Op.embed (Chain.shift j h) ⁅A, B⁆ =
      ⁅Op.embed (Chain.shift j h) A, Op.embed (Chain.shift j h) B⁆ := by
  simp only [Ring.lie_def, Op.embed_sub, Op.embed_mul]

private theorem source_sum (h : 6 ≤ L) (v a c : ℝ) :
    let fit : 4 ≤ L := by omega
    ⁅densitySum (show 3 ≤ L by omega) (three v a c), commutatorSum (by omega) (three v a c)⁆ =
      eta v a c • (densitySum fit (win (Pauli.matrix .X) P) -
        densitySum fit (win P (Pauli.matrix .X))) +
      theta v a • (densitySum fit (win P n) - densitySum fit (win n P)) := by
  intro fit
  rw [three_eq, reduction h]
  have loc := window_source v a c
  dsimp only at loc
  have localEq (j : Fin L) := congrArg (Op.embed (Chain.shift j fit)) loc
  simp only [embed_bracket, Op.embed_add, place_left, place_right] at localEq
  simp only [localEq, Op.embed_smul, Op.embed_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum, map_add, map_sub, map_smul, densitySum,
    Chain.translationSum, Boundary.starts]

private def vac (y : Basis .periodic L) (j : Fin L) : ℂ :=
  if y.val j = 0 then 1 else 0

omit [NeZero L] in
private theorem vac_entry (x y : Basis .periodic L) (j : Fin L) :
    P (x.val j) (y.val j) = (1 : Site) (x.val j) (y.val j) * vac y j := by
  unfold vac
  generalize x.val j = r
  generalize y.val j = s
  fin_cases r <;> fin_cases s <;> simp [P]

private theorem left_entry (h : 4 ≤ L) (j : Fin L) (M : Site) (x y : Basis .periodic L) :
    Op.embed (Chain.shift j h) (win M P) x.val y.val =
      localTerm (show 3 ≤ L by omega) M j x.val y.val * vac y (j + 1 + 1 + 1) := by
  rw [← place_left h]
  have e3 : Chain.offset j 3 = j + 1 + 1 + 1 := by rw [offset_succ j 2, offset_two]
  simp only [Op.embed_apply]
  split
  · simp [win, word, Fin.prod_univ_four, e3, vac_entry x y (j + 1 + 1 + 1), mul_assoc]
  · simp

private theorem right_entry (h : 4 ≤ L) (j : Fin L) (M : Site) (x y : Basis .periodic L) :
    Op.embed (Chain.shift j h) (win P M) x.val y.val =
      localTerm (show 3 ≤ L by omega) M (j + 1) x.val y.val * vac y j := by
  rw [← place_right h]
  simp only [Op.embed_apply]
  split
  · simp [win, word, Fin.prod_univ_four, vac_entry x y j]
    ring
  · simp

private theorem local_n (h : 3 ≤ L) (j : Fin L) (x y : Basis .periodic L) :
    localTerm h n j x.val y.val = if x = y then 1 - vac y (j + 1) else 0 := by
  by_cases e : x = y
  · subst x
    have lo := y.property j (Finset.mem_univ _)
    have hi := y.property (j + 1) (Finset.mem_univ _)
    rw [offset_one] at lo hi
    by_cases hc : y.val (j + 1) = 0
    · simp [localTerm, guarded, Op.embed_apply, Fin.prod_univ_three, offset_one, n, hc, vac]
    have hl := lo.resolve_right hc
    have hr := hi.resolve_left hc
    have hv : y.val (j + 1) = 1 := by omega
    simp [localTerm, guarded, Op.embed_apply, Fin.prod_univ_three, offset_one, offset_two, n,
      P, hv, hl, hr, vac]
  rw [ite_eq_right e]
  by_contra hn
  have mem : guarded n ∈ densitySpace 3 := Submodule.subset_span (Or.inr ⟨n, rfl⟩)
  have off := support_three mem h j hn
  apply e
  apply Subtype.ext
  funext i
  by_cases hi : j + 1 = i
  · subst i
    by_contra he
    simp [localTerm, guarded, Op.embed_apply, Fin.prod_univ_three, offset_one, n, he] at hn
  exact off i hi

/-- Legality removes the two guards next to an occupied center. Translation
then identifies both distance-two pair counts. -/
private theorem diagonal_diff (h : 4 ≤ L) :
    densitySum h (win P n) = densitySum h (win n P) := by
  ext x y
  simp only [densitySum, compress_apply, Chain.translationSum, Boundary.starts, Matrix.sum_apply,
    left_entry, right_entry, local_n]
  by_cases e : x = y
  · simp only [ite_eq_left e, sub_mul, one_mul, Finset.sum_sub_distrib]
    have shift (f : Fin L → ℂ) : ∑ j, f (j + 1) = ∑ j, f j :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin L)) f
    rw [shift (fun j => vac y (j + 1 + 1)), shift (fun j => vac y (j + 1)), shift (vac y),
      shift (fun j => vac y j * vac y (j + 1 + 1))]
    simp only [mul_comm]
  · simp [e]

/-- The uncorrected commutator vanishes on the RSOS curve. -/
public theorem rsos_commutator (hL : 6 ≤ L) (v a c : ℝ) (h : a ^ 2 = v * (c - 2 * v)) :
    ⁅densitySum (show 3 ≤ L by omega) (three v a c), commutatorSum (show 3 ≤ L by omega) (three v a c)⁆ =
      0 := by
  have hη : eta v a c = 0 := by
    unfold eta
    rw [show (a : ℂ) ^ 2 = (v : ℂ) * (c - 2 * v) by exact_mod_cast h, sub_self, mul_zero]
  rw [source_sum hL]
  simp [hη, diagonal_diff]

private theorem flip_diff_entry (h : 4 ≤ L) (i : Fin L) (x y : Basis .periodic L)
    (hx : ChangesAt i x y) :
    (densitySum h (win (Pauli.matrix .X) P) - densitySum h (win P (Pauli.matrix .X))) x y =
      vac y (i + 1 + 1) - vac y (i - 1 - 1) := by
  have step (j : Fin L) :
      localTerm (show 3 ≤ L by omega) (Pauli.matrix .X) j x.val y.val =
        if j + 1 = i then 1 else 0 := by
    change compress .periodic L (Op.embed (Chain.shift j (show 3 ≤ L by omega))
      (Op.tensor ![P, Pauli.matrix .X, P])) x y = _
    rw [pxp_compression, flip_entry]
    by_cases hj : j + 1 = i
    · simp [hj, hx]
    · have hf : ¬ChangesAt (j + 1) x y := fun h' => hx.2 (h'.1 i hj)
      simp [hj, hf]
  simp only [densitySum, compress_apply, Chain.translationSum, Boundary.starts, Matrix.sum_apply,
    Matrix.sub_apply, left_entry, right_entry, step]
  simp [ite_mul, ← eq_sub_iff_add_eq]

/-- For the pure flip density, two reflected transitions from a single excitation
have opposite nonzero entries in the uncorrected commutator. -/
public theorem pxp_commutator_ne (hL : 6 ≤ L) (a : ℝ) (ha : a ≠ 0)
    (x z y : Basis .periodic L) (hx : ChangesAt 2 x y) (hz : ChangesAt (-2) z y)
    (hy : ∀ i, y.val i = if i = 0 then 1 else 0) :
    let Q := ⁅densitySum (show 3 ≤ L by omega) (three 0 a 0),
      commutatorSum (show 3 ≤ L by omega) (three 0 a 0)⁆
    Q x y ≠ Q z y := by
  have hp : (2 : Fin L) + 2 ≠ 0 := by
    intro he
    have ev := congrArg Fin.val he
    change (2 % L + 2 % L) % L = 0 at ev
    rw [Nat.mod_eq_of_lt (show 2 < L by omega),
      Nat.mod_eq_of_lt (show 2 + 2 < L by omega)] at ev
    contradiction
  have hm : -(2 : Fin L) - 2 ≠ 0 := by
    rw [sub_eq_add_neg, ← neg_add, neg_ne_zero]
    exact hp
  have hη : eta 0 a 0 ≠ 0 := by simp [eta, ha]
  dsimp only
  rw [source_sum hL]
  simpa [theta, Matrix.smul_apply, flip_diff_entry _ _ _ _ hx, flip_diff_entry _ _ _ _ hz,
    add_assoc, sub_sub, one_add_one_fin, vac, hy, hp, hm] using
    (neg_ne_self.mpr hη).symm

end
end Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition
