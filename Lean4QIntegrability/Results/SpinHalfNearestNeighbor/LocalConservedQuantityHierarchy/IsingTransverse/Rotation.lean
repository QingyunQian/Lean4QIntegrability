module

public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Mathlib.Algebra.BigOperators.Intervals

/-! Translation of chain operators around a ring, and the commutator of two sums over all
translates.

`translate d` moves an operator `d` sites around the ring and is multiplicative. `orbitSum X`
is the sum of the `N` translates of `X`. The commutator of two such sums is again one
(`bracket_orbitSum`). Its summand pairs the first operator with the translates of the second
that do not cross the cut between the last site and the first, and the remaining pairs are
moved so that the second operator stays in place. With both operators supported on short
intervals at the first sites, no operator in the summand crosses the cut. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse

open Chain (offset shift)
open Finset

/-! ### The commutator as a bilinear operation -/

section Bracket

variable {R : Type*} [Ring R]

/-- The commutator `x y - y x`. -/
def bracket (x y : R) : R := x * y - y * x

theorem commute_iff_bracket {x y : R} : Commute x y ↔ bracket x y = 0 :=
  sub_eq_zero.symm

theorem bracket_skew (x y : R) : bracket x y = -bracket y x := by
  simp only [bracket, neg_sub]

theorem bracket_add_left (x y z : R) : bracket (x + y) z = bracket x z + bracket y z := by
  simp only [bracket, add_mul, mul_add]
  abel

theorem bracket_add_right (x y z : R) : bracket x (y + z) = bracket x y + bracket x z := by
  simp only [bracket, add_mul, mul_add]
  abel

theorem bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → R) (y : R) :
    bracket (∑ i ∈ s, f i) y = ∑ i ∈ s, bracket (f i) y := by
  simp only [bracket, sum_mul, mul_sum, sum_sub_distrib]

theorem bracket_sum_right {ι : Type*} (s : Finset ι) (x : R) (f : ι → R) :
    bracket x (∑ i ∈ s, f i) = ∑ i ∈ s, bracket x (f i) := by
  simp only [bracket, sum_mul, mul_sum, sum_sub_distrib]

variable [Algebra ℂ R]

theorem bracket_smul_left (c : ℂ) (x y : R) : bracket (c • x) y = c • bracket x y := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem bracket_smul_right (c : ℂ) (x y : R) : bracket x (c • y) = c • bracket x y := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

end Bracket

variable {B : Type*} [DecidableEq B] [Fintype B] {N : ℕ}

/-- The rotation of the ring by `d` sites. -/
def rot (N d : ℕ) : Fin N ↪ Fin N where
  toFun i := offset i d
  inj' i j h := (offset_start_injective d i j).mp h

@[simp] theorem rot_apply (d : ℕ) (i : Fin N) : rot N d i = offset i d := rfl

theorem rot_trans (a b : ℕ) : (rot N a).trans (rot N b) = rot N (a + b) :=
  Function.Embedding.ext fun i => by simp [offset_add]

/-- A block that starts at `j`, moved `d` sites, is the block that starts at `j + d`. -/
theorem shift_trans_rot {m : ℕ} (j : Fin N) (h : m ≤ N) (d : ℕ) :
    (shift j h).trans (rot N d) = shift (offset j d) h :=
  Function.Embedding.ext fun a => by
    simp only [Function.Embedding.trans_apply, Chain.shift_apply, rot_apply, offset_add]
    rw [Nat.add_comm]

omit [Fintype B] in
theorem embed_eq_self (e : Fin N ↪ Fin N) (h : ∀ i, e i = i) (X : Op B (Fin N)) :
    Op.embed e X = X := by
  have comp (s : Fin N → B) : s ∘ e = s := funext fun i => by simp [h]
  ext s t
  rw [Op.embed_apply, ite_eq_left (fun i hi => absurd (h i) (hi i)), comp, comp]

/-- The operator moved `d` sites around the ring. -/
def translate (d : ℕ) : Op B (Fin N) →ₗ[ℂ] Op B (Fin N) := Op.embedLinear (rot N d)

theorem translate_mul (d : ℕ) (X Y : Op B (Fin N)) :
    translate d (X * Y) = translate d X * translate d Y :=
  Op.embed_mul _ _ _

theorem translate_bracket (d : ℕ) (X Y : Op B (Fin N)) :
    translate d (bracket X Y) = bracket (translate d X) (translate d Y) := by
  simp only [bracket, map_sub, translate_mul]

omit [Fintype B] in
theorem translate_translate (a b : ℕ) (X : Op B (Fin N)) :
    translate b (translate a X) = translate (a + b) X := by
  change Op.embed (rot N b) (Op.embed (rot N a) X) = Op.embed (rot N (a + b)) X
  rw [Op.embed_embed, rot_trans]

omit [Fintype B] in
@[simp] theorem translate_zero (X : Op B (Fin N)) : translate 0 X = X :=
  embed_eq_self _ (fun i => by simp) X

omit [Fintype B] in
/-- Going once around the ring changes nothing. -/
theorem translate_card (X : Op B (Fin N)) : translate N X = X :=
  embed_eq_self _ (fun i => Fin.ext (by simp [offset, Nat.mod_eq_of_lt i.isLt])) X

/-- The sum of all translates of an operator. -/
def orbitSum : Op B (Fin N) →ₗ[ℂ] Op B (Fin N) := ∑ d ∈ range N, translate d

omit [Fintype B] in
theorem orbitSum_apply (X : Op B (Fin N)) : orbitSum X = ∑ d ∈ range N, translate d X := by
  simp [orbitSum]

omit [Fintype B] in
private theorem orbitSum_translate_one (X : Op B (Fin N)) :
    orbitSum (translate 1 X) = orbitSum X := by
  rw [orbitSum_apply, orbitSum_apply]
  simp only [translate_translate]
  have key := (sum_range_succ' (fun d => translate d X) N).symm.trans
    (sum_range_succ (fun d => translate d X) N)
  rw [translate_card, translate_zero] at key
  have same : ∑ d ∈ range N, translate (1 + d) X = ∑ d ∈ range N, translate (d + 1) X :=
    sum_congr rfl fun d _ => by rw [Nat.add_comm]
  rw [same]
  exact add_right_cancel key

omit [Fintype B] in
/-- The sum over all translates does not see where the operator started. -/
theorem orbitSum_translate (d : ℕ) (X : Op B (Fin N)) :
    orbitSum (translate d X) = orbitSum X := by
  induction d with
  | zero => rw [translate_zero]
  | succ d ih => rw [← translate_translate d 1, orbitSum_translate_one, ih]

omit [Fintype B] in
theorem translate_orbitSum (d : ℕ) (X : Op B (Fin N)) :
    translate d (orbitSum X) = orbitSum X := by
  conv_rhs => rw [← orbitSum_translate d X, orbitSum_apply]
  rw [orbitSum_apply, map_sum]
  exact sum_congr rfl fun c _ => by
    rw [translate_translate, translate_translate, Nat.add_comm]

private theorem orbitSum_bracket (A C : Op B (Fin N)) :
    bracket (orbitSum A) (orbitSum C) = orbitSum (bracket A (orbitSum C)) := by
  have left : orbitSum A * orbitSum C = orbitSum (A * orbitSum C) := by
    rw [orbitSum_apply A, sum_mul, orbitSum_apply (A * orbitSum C)]
    exact sum_congr rfl fun d _ => by rw [translate_mul, translate_orbitSum]
  have right : orbitSum C * orbitSum A = orbitSum (orbitSum C * A) := by
    rw [orbitSum_apply A, mul_sum, orbitSum_apply (orbitSum C * A)]
    exact sum_congr rfl fun d _ => by rw [translate_mul, translate_orbitSum]
  rw [bracket, bracket, map_sub, left, right]

/-- The commutator of two sums over translates. Translates of `C` by at most `N - q` sites
are paired with `A` in place, and for the remaining `q - 1` translates the pair is moved
back so that `C` is in place and `A` is translated by fewer than `q` sites. -/
theorem bracket_orbitSum (A C : Op B (Fin N)) {q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) :
    bracket (orbitSum A) (orbitSum C) =
      orbitSum (∑ d ∈ Ico 0 (N - q + 1), bracket A (translate d C)
        + ∑ d ∈ Ico 1 q, bracket (translate d A) C) := by
  have move (d : ℕ) (hd : d ≤ N) :
      orbitSum (bracket A (translate d C)) = orbitSum (bracket (translate (N - d) A) C) := by
    rw [← orbitSum_translate (N - d) (bracket A (translate d C)), translate_bracket,
      translate_translate, Nat.add_sub_cancel' hd, translate_card]
  have reflect := sum_Ico_reflect (fun d => orbitSum (bracket (translate d A) C)) (N - q + 1)
    (Nat.le_succ N)
  rw [show N + 1 - N = 1 by omega, show N + 1 - (N - q + 1) = q by omega] at reflect
  rw [orbitSum_bracket, orbitSum_apply C, bracket_sum_right, range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le (N - q + 1)) (by omega : N - q + 1 ≤ N), map_add,
    map_add, map_sum (orbitSum) _ (Ico (N - q + 1) N), map_sum (orbitSum) _ (Ico 1 q), ← reflect]
  congr 1
  exact sum_congr rfl fun d hd => move d (by have := mem_Ico.mp hd; omega)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
