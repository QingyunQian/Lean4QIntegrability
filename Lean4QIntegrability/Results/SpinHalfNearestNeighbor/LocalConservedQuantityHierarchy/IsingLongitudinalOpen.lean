module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenFree
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The Ising chain in a longitudinal field has a hierarchy of commuting strings.

A symmetric exchange matrix of rank one is `c • u uᵀ` and a field in its image is `t • u`.
With `S = u · σ` the Hamiltonian is `c ∑ⱼ Sⱼ Sⱼ₊₁ + t ∑ⱼ Sⱼ`. Every product of `S` over a
set of sites commutes with it and with every other such product. The witnesses are the
products over the first `k` sites, for `k ≥ 3`. The exchange axis is kept general: no
rotation to the Z axis is used. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy

/-! ### The exchange axis -/

/-- On the stratum the exchange is `c • u uᵀ` with `c ≠ 0` and the field is `t • u`.
The vector `u` is a row of the exchange matrix through a nonzero diagonal entry. -/
private theorem axis_form (p : Parameters) (hp : isingLongitudinal p) :
    ∃ (c t : ℝ) (u : Fin 3 → ℝ) (α : Fin 3), c ≠ 0 ∧ u α ≠ 0 ∧
      (∀ i j, p.J i j = c * u i * u j) ∧ ∀ i, p.b i = t * u i := by
  obtain ⟨symm, rank, image⟩ := hp
  have sym : ∀ i j, p.J i j = p.J j i := symmetric_iff_entries.mp symm
  have minors := rank_le_one_iff_minors.mp rank.le
  obtain ⟨i, j, entry⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
  have diagonal : p.J i i ≠ 0 := by
    intro zero
    have e := minors i j i j
    rw [zero, zero_mul, sym j i] at e
    exact entry (mul_self_eq_zero.mp e.symm)
  have pivot (k l : Fin 3) : p.J i i * p.J k l = p.J i l * p.J k i := minors i k i l
  obtain ⟨t, field⟩ := (fieldInImage_iff_pivot p diagonal pivot).mp image
  refine ⟨1 / p.J i i, t, fun k => p.J i k, i, one_div_ne_zero diagonal, diagonal, ?_, ?_⟩
  · intro k l
    have e := pivot k l
    rw [sym k i] at e
    field_simp
    linear_combination e
  · intro k
    rw [field k, sym k i]

/-- The spin component along `u`, with the Pauli matrices as the Cartesian components. -/
private noncomputable def axisMatrix (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α, (u α : ℂ) • (axis α).matrix

private theorem axisMatrix_isHermitian (u : Fin 3 → ℝ) : (axisMatrix u).IsHermitian := by
  rw [Matrix.IsHermitian, axisMatrix, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_smul, (Pauli.matrix_isHermitian _).eq, Complex.star_def,
    Complex.conj_ofReal]

private theorem axis_ne_I (α : Fin 3) : axis α ≠ .I := by
  fin_cases α <;> simp [axis]

private theorem trace_axis (α : Fin 3) : (axis α).matrix.trace = 0 := by
  fin_cases α <;> simp [axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two]

private theorem trace_axisMatrix (u : Fin 3 → ℝ) : (axisMatrix u).trace = 0 := by
  simp [axisMatrix, Matrix.trace_sum, Matrix.trace_smul, trace_axis]

private theorem trace_axis_mul (u : Fin 3 → ℝ) (α : Fin 3) :
    ((axis α).matrix * axisMatrix u).trace = 2 * u α := by
  fin_cases α <;>
    simp [axisMatrix, axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
  · ring
  · linear_combination (-2 * (u 1 : ℂ)) * Complex.I_sq
  · ring

/-! ### Products of the axis component over a set of sites -/

/-- The matrix `S` at every site of `A` and the identity elsewhere. -/
private noncomputable def stringOp {N : ℕ} (S : Matrix (Fin 2) (Fin 2) ℂ) (A : Finset (Fin N)) :
    Op (Fin 2) (Fin N) :=
  Op.tensor fun i => if i ∈ A then S else 1

private theorem stringOp_commute {N : ℕ} (S : Matrix (Fin 2) (Fin 2) ℂ) (A B : Finset (Fin N)) :
    Commute (stringOp S A) (stringOp S B) := by
  rw [Commute, SemiconjBy, stringOp, stringOp, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

private theorem stringOp_isHermitian {N : ℕ} {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.IsHermitian)
    (A : Finset (Fin N)) : (stringOp S A).IsHermitian := by
  rw [Matrix.IsHermitian, stringOp, Op.tensor_conjTranspose]
  congr 1
  funext i
  split_ifs
  · exact hS.eq
  · exact Matrix.conjTranspose_one

private theorem site_eq_stringOp {N : ℕ} (S : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin N) :
    Op.site S j = stringOp S {j} := by
  rw [Op.site, stringOp]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

/-- The same matrix on every site of a block is the product over the sites of the block. -/
private theorem embed_tensor_const {m N : ℕ} (e : Fin m ↪ Fin N) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.embed e (Op.tensor fun _ : Fin m => S) = stringOp S (Finset.univ.map e) := by
  ext s t
  simp only [Op.embed_apply, stringOp, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      have outside : i ∉ Finset.univ.map e := fun h => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp h
        exact hi ⟨a, rfl⟩
      rw [ite_eq_right outside, agrees i fun a h => hi ⟨a, h⟩]
      exact Matrix.one_apply_eq _
    · intro a
      rw [ite_eq_left (Finset.mem_map_of_mem e (Finset.mem_univ a))]
  · push Not at agrees
    obtain ⟨i, off, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have outside : i ∉ Finset.univ.map e := fun h => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp h
      exact off a rfl
    rw [ite_eq_right outside]
    exact Matrix.one_apply_ne different

/-- The block of `m` consecutive sites starting at `j`. -/
private abbrev block {m N : ℕ} (j : Fin N) (h : m ≤ N) : Finset (Fin N) :=
  Finset.univ.map (Chain.shift j h)

private theorem card_block {m N : ℕ} (j : Fin N) (h : m ≤ N) : (block j h).card = m := by
  simp [block]

private theorem stringOp_block_mem_rangeLE {m N k : ℕ} (S : Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin N) (h : m ≤ N) (hk : m ≤ k) (hj : j ∈ Boundary.openFree.starts N m) :
    stringOp S (block j h) ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  rw [block, ← embed_tensor_const]
  exact Chain.embed_shift_mem_rangeLE h hk hj _

/-! ### Pauli coefficients of the products -/

/-- The Pauli string with the axis label `α` on `A` and the identity elsewhere. -/
private def axisWord {N : ℕ} (α : Fin 3) (A : Finset (Fin N)) : PauliWord N :=
  fun i => if i ∈ A then axis α else .I

private theorem trace_tensor {N : ℕ} (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (Op.tensor M).trace = ∏ i, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Op.tensor_apply]
  exact (Fintype.prod_sum fun i a => M i a a).symm

private theorem coeff_sum {N : ℕ} {ι : Type*} (w : PauliWord N) (s : Finset ι)
    (f : ι → Op (Fin 2) (Fin N)) : w.coeff (∑ x ∈ s, f x) = ∑ x ∈ s, w.coeff (f x) := by
  simp [PauliWord.coeff, Matrix.mul_sum, Matrix.trace_sum, div_eq_mul_inv, Finset.sum_mul]

/-- A product over `B` has the coefficient `u_α ^ |A|` on the `α` string over `A = B` and
none on the `α` string over any other set of sites. -/
private theorem coeff_stringOp {N : ℕ} (u : Fin 3 → ℝ) (α : Fin 3) (A B : Finset (Fin N)) :
    (axisWord α A).coeff (stringOp (axisMatrix u) B) =
      if A = B then (u α : ℂ) ^ A.card else 0 := by
  have factor (i : Fin N) :
      ((axisWord α A i).matrix * (if i ∈ B then axisMatrix u else 1)).trace / 2 =
        if i ∈ A then (if i ∈ B then (u α : ℂ) else 0) else (if i ∈ B then 0 else 1) := by
    unfold axisWord
    split_ifs
    · rw [trace_axis_mul]
      simp
    · simp [trace_axis]
    · simp [Pauli.matrix, trace_axisMatrix]
    · simp [Pauli.matrix]
  have product : (axisWord α A).coeff (stringOp (axisMatrix u) B) =
      ∏ i, if i ∈ A then (if i ∈ B then (u α : ℂ) else 0) else (if i ∈ B then 0 else 1) := by
    rw [PauliWord.coeff, PauliWord.matrix, PauliString.toOp, stringOp, Op.tensor_mul,
      trace_tensor]
    simp only [← factor]
    rw [Finset.prod_div_distrib]
    simp
  rw [product]
  split_ifs with same
  · subst same
    have diagonal (i : Fin N) :
        (if i ∈ A then (if i ∈ A then (u α : ℂ) else 0) else (if i ∈ A then 0 else 1)) =
          if i ∈ A then (u α : ℂ) else 1 := by
      split_ifs <;> rfl
    simp only [diagonal, Fintype.prod_ite_mem, Finset.prod_const]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra none
      push Not at none
      exact same (Finset.ext none)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp_all

/-- A cyclic interval of `k` sites holds at most `k` nonidentity factors. -/
private theorem card_le_of_within {N k : ℕ} {α : Fin 3} {A : Finset (Fin N)}
    (h : (axisWord α A).Within k) : A.card ≤ k := by
  have active (i : Fin N) (hi : i ∈ A) : axisWord α A i ≠ .I := by
    rw [axisWord, ite_eq_left hi]
    exact axis_ne_I α
  rcases h with allId | ⟨s, hs⟩
  · have empty : A = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => active i hi (allId i)
    simp [empty]
  · have sub : A ⊆ (Finset.range k).image (Chain.offset s) := by
      intro i hi
      obtain ⟨d, dk, rfl⟩ := hs i (active i hi)
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr dk, rfl⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range k).le)

/-- A product over more than `k` sites is not of range `k`, since a string that needs
more than `k` sites appears in it. -/
private theorem stringOp_notMem_rangeLE {N k : ℕ} {u : Fin 3 → ℝ} {α : Fin 3} (hα : u α ≠ 0)
    {A : Finset (Fin N)} (hk : k < A.card) :
    stringOp (axisMatrix u) A ∉ Chain.rangeLE (Fin 2) .openFree N k := by
  intro mem
  have zero := PauliWord.coeff_eq_zero_of_not_within mem (axisWord α A)
    fun h => absurd (card_le_of_within h) (by omega)
  rw [coeff_stringOp, ite_eq_left rfl] at zero
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hα) zero

/-! ### The Hamiltonian -/

private theorem bondDensity_eq (p : Parameters) {c : ℝ} {u : Fin 3 → ℝ}
    (hJ : ∀ i j, p.J i j = c * u i * u j) :
    bondDensity p = (c : ℂ) • Op.tensor fun _ : Fin 2 => axisMatrix u := by
  ext s t
  simp only [bondDensity, PauliString.toOp, axisMatrix, hJ, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_three, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
  ring

private theorem site_axisMatrix {N : ℕ} (u : Fin 3 → ℝ) (j : Fin N) :
    Op.site (axisMatrix u) j = ∑ α, (u α : ℂ) • Op.site (axis α).matrix j := by
  have entry (A : Matrix (Fin 2) (Fin 2) ℂ) (s t : Fin N → Fin 2) : Op.site A j s t =
      A (s j) (t j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (s i) (t i) := by
    rw [Op.site, Op.tensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  ext s t
  simp only [entry, axisMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]

/-- On the stratum the Hamiltonian is a combination of products of the axis component. -/
private theorem hamiltonian_eq (p : Parameters) {c t : ℝ} {u : Fin 3 → ℝ}
    (hJ : ∀ i j, p.J i j = c * u i * u j) (hb : ∀ i, p.b i = t * u i) {N : ℕ} (hN : 2 ≤ N) :
    hamiltonian .openFree p N =
      (c : ℂ) • ∑ j ∈ Boundary.openFree.starts N 2, stringOp (axisMatrix u) (block j hN)
        + (t : ℂ) • ∑ j : Fin N, stringOp (axisMatrix u) {j} := by
  rw [hamiltonian, dite_eq_left hN, Chain.translationSum, bondDensity_eq p hJ]
  congr 1
  · simp only [Op.embed_smul, embed_tensor_const, Finset.smul_sum]
  · simp only [← site_eq_stringOp, site_axisMatrix, hb, Complex.ofReal_mul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]

private theorem hamiltonian_commute (p : Parameters) {c t : ℝ} {u : Fin 3 → ℝ}
    (hJ : ∀ i j, p.J i j = c * u i * u j) (hb : ∀ i, p.b i = t * u i) {N : ℕ} (hN : 2 ≤ N)
    (A : Finset (Fin N)) : Commute (hamiltonian .openFree p N) (stringOp (axisMatrix u) A) := by
  rw [hamiltonian_eq p hJ hb hN]
  exact ((Commute.sum_left _ _ _ fun _ _ => stringOp_commute _ _ _).smul_left _).add_left
    ((Commute.sum_left _ _ _ fun _ _ => stringOp_commute _ _ _).smul_left _)

/-- The bond terms put the two-site string on the first bond into the Hamiltonian, and
a string on two distinct sites is not of range one. -/
private theorem hamiltonian_notMem_rangeLE_one (p : Parameters) {c t : ℝ} {u : Fin 3 → ℝ}
    {α : Fin 3} (hc : c ≠ 0) (hα : u α ≠ 0) (hJ : ∀ i j, p.J i j = c * u i * u j)
    (hb : ∀ i, p.b i = t * u i) {N : ℕ} (hN : 2 ≤ N) :
    hamiltonian .openFree p N ∉ Chain.rangeLE (Fin 2) .openFree N 1 := by
  intro mem
  let first : Fin N := ⟨0, by omega⟩
  have zero := PauliWord.coeff_eq_zero_of_not_within mem (axisWord α (block first hN))
    fun h => absurd (card_le_of_within h) (by rw [card_block]; omega)
  have single (j : Fin N) : block first hN ≠ {j} := fun e => by
    have cards := congrArg Finset.card e
    rw [card_block, Finset.card_singleton] at cards
    omega
  rw [hamiltonian_eq p hJ hb hN, PauliWord.coeff_add, PauliWord.coeff_smul,
    PauliWord.coeff_smul, coeff_sum, coeff_sum] at zero
  simp only [coeff_stringOp, single, ite_false, Finset.sum_const_zero, mul_zero, add_zero,
    card_block, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul] at zero
  have count :
      ((Boundary.openFree.starts N 2).filter fun j : Fin N => block first hN = block j hN).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨first, Finset.mem_filter.mpr ⟨by simp [Boundary.starts, first]; omega, rfl⟩⟩
  have cu : (u α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have cc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  exact mul_ne_zero cc (mul_ne_zero (Nat.cast_ne_zero.mpr count) (pow_ne_zero 2 cu)) zero

/-! ### The witnesses -/

/-- The first `k` sites of the chain. -/
private def firstSites (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => i.val < k

private theorem firstSites_eq_block {N k : ℕ} (hN : 0 < N) (h : k ≤ N) :
    firstSites N k = block (⟨0, hN⟩ : Fin N) h := by
  ext i
  simp only [firstSites, Finset.mem_filter, Finset.mem_univ, true_and, block, Finset.mem_map,
    Chain.shift_apply]
  constructor
  · intro small
    exact ⟨⟨i.val, small⟩, Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])⟩
  · rintro ⟨a, rfl⟩
    simp [Nat.mod_eq_of_lt (a.isLt.trans_le h)]

/-- The symmetric exchange `e_z e_zᵀ` with the field along Z lies on the stratum. -/
private theorem stratum_nonempty : ∃ p : Parameters, isingLongitudinal p := by
  refine ⟨⟨Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1], ![0, 0, 1]⟩, ?_, ?_, ![0, 0, 1], ?_⟩
  · exact symmetric_iff_entries.mpr fun i j => by simp [Matrix.vecMulVec_apply, mul_comm]
  · have upper : (Matrix.vecMulVec ![(0 : ℝ), 0, 1] ![0, 0, 1]).rank ≤ 1 :=
      Matrix.rank_vecMulVec_le _ _
    have lower : 0 < (Matrix.vecMulVec ![(0 : ℝ), 0, 1] ![0, 0, 1]).rank :=
      rank_pos_iff_entry.mpr ⟨2, 2, by simp [Matrix.vecMulVec_apply]⟩
    change (Matrix.vecMulVec ![(0 : ℝ), 0, 1] ![0, 0, 1]).rank = 1
    omega
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]

/-- The Ising chain in a longitudinal field with free ends has a hierarchy of commuting local
conserved quantities. For each `k ≥ 3`, take the product of the exchange-axis component over
the first `k` sites of the open chain. -/
public theorem openFreeIsingLongitudinal :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.isingLongitudinal := by
  have bound (p : Parameters) : EventualRangeBound (family .openFree p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩
  refine ⟨stratum_nonempty, fun p _ => ?_, fun p hp => ?_⟩
  · exact ⟨le_rfl, fun m => ⟨max 1 m, le_max_left 1 m, le_max_right 1 m⟩,
      fun N _ => hamiltonian_isHermitian .openFree p N, 2, bound p⟩
  · obtain ⟨c, t, u, α, hc, hα, hJ, hb⟩ := axis_form p hp
    refine ⟨2, ⟨bound p, fun s hs ⟨threshold, eventually⟩ => ?_⟩,
      fun a => a + 2, fun a => 2 * (a + 2), by norm_num, fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩,
      fun N hN => ?_⟩
    · have large : (2 : ℕ) ≤ max 2 threshold := le_max_left 2 threshold
      exact hamiltonian_notMem_rangeLE_one p hc hα hJ hb large
        (Chain.rangeLE_mono (by omega) (eventually _ (show 1 ≤ max 2 threshold by omega) (le_max_right 2 threshold)))
    · refine ⟨fun a => stringOp (axisMatrix u) (firstSites N (a.val + 2)), fun a => ?_,
        fun a b => stringOp_commute _ _ _⟩
      have fits : a.val + 2 ≤ N := by have reached := a.2.2; dsimp at reached; omega
      have two : 2 ≤ N := by omega
      have sites := firstSites_eq_block (by omega : 0 < N) fits
      refine ⟨stringOp_isHermitian (axisMatrix_isHermitian u) _,
        ⟨?_, hamiltonian_commute p hJ hb two _⟩, ?_⟩
      · change stringOp (axisMatrix u) (firstSites N (a.val + 2)) ∈
          Chain.rangeLE (Fin 2) .openFree N (a.val + 2)
        rw [sites]
        exact stringOp_block_mem_rangeLE _ _ fits le_rfl (by simp [Boundary.starts]; omega)
      · change stringOp (axisMatrix u) (firstSites N (a.val + 2)) ∉
          Chain.rangeLE (Fin 2) .openFree N (a.val + 2 - 1)
        rw [sites]
        exact stringOp_notMem_rangeLE hα (by rw [card_block]; omega)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
