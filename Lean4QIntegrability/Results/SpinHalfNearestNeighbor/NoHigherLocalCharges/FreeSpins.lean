module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Free spins in a uniform field have a conserved three-site string above their
interaction range.

Without exchange the Hamiltonian is `∑ⱼ b · σⱼ`. With a unit of field `u` and `S = u · σ`
it is `t ∑ⱼ Sⱼ`, where `u = b` and `t = 1` in a nonzero field, and `u = e_z` and `t = 0`
at zero field. The field axis is kept general: no rotation to the Z axis is used.

The interaction range `r` of the criterion is the least `t` such that the Hamiltonian has
range at most `t` at every sufficiently large length. It depends on the field. At zero
field the Hamiltonian vanishes and `r = 0`. In a nonzero field the Hamiltonian is a sum of
one-site terms, and on every ring the one-site string on the first site has a nonzero
coefficient in it, so `r = 1`.

The witness is the same in both cases: the product `S₀ S₁ S₂` on a ring of `max 6 B`
sites. It commutes with the Hamiltonian, has range at most three, and is not of range two,
because the three-site Pauli string along a nonzero component of `u` has a nonzero
coefficient in it. Its exact range three exceeds `r ≤ 1` at arbitrarily large lengths.

The proof is direct. It does not pass through the commuting hierarchy of the same
subdomain or the exclusion between the two criteria, and the operator lemmas of the
hierarchy proof, which are private there, are repeated here. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.FreeSpins

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.NoHigherLocalCharges

/-! ### The field axis -/

/-- The spin component along `u`, with the Pauli matrices as the Cartesian components. -/
private noncomputable def axisMatrix (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α, (u α : ℂ) • (axis α).matrix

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
    (j : Fin N) (h : m ≤ N) (hk : m ≤ k) :
    stringOp S (block j h) ∈ Chain.rangeLE (Fin 2) .periodic N k := by
  rw [block, ← embed_tensor_const]
  exact Chain.embed_shift_mem_rangeLE h hk (by simp [Boundary.starts]) _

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
    stringOp (axisMatrix u) A ∉ Chain.rangeLE (Fin 2) .periodic N k := by
  intro mem
  have zero := PauliWord.coeff_eq_zero_of_not_within mem (axisWord α A)
    fun h => absurd (card_le_of_within h) (by omega)
  rw [coeff_stringOp, ite_eq_left rfl] at zero
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hα) zero

/-! ### The Hamiltonian -/

private theorem bondDensity_eq_zero (p : Parameters) (hJ : freeSpins p) : bondDensity p = 0 := by
  have zero : p.J = 0 := hJ
  simp [bondDensity, zero]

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

/-- Without exchange the Hamiltonian is the sum of the field-axis component over the
sites, at every length. -/
private theorem hamiltonian_eq (p : Parameters) (hJ : freeSpins p) {t : ℝ} {u : Fin 3 → ℝ}
    (hb : ∀ i, p.b i = t * u i) (N : ℕ) :
    hamiltonian .periodic p N = (t : ℂ) • ∑ j : Fin N, stringOp (axisMatrix u) {j} := by
  have bonds :
      (if h : 2 ≤ N then Chain.translationSum .periodic h (bondDensity p) else 0) = 0 := by
    split
    · simp [Chain.translationSum, bondDensity_eq_zero p hJ]
    · rfl
  rw [hamiltonian, bonds, zero_add]
  simp only [← site_eq_stringOp, site_axisMatrix, hb, Complex.ofReal_mul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]

private theorem hamiltonian_commute (p : Parameters) (hJ : freeSpins p) {t : ℝ}
    {u : Fin 3 → ℝ} (hb : ∀ i, p.b i = t * u i) {N : ℕ} (A : Finset (Fin N)) :
    Commute (hamiltonian .periodic p N) (stringOp (axisMatrix u) A) := by
  rw [hamiltonian_eq p hJ hb]
  exact (Commute.sum_left _ _ _ fun _ _ => stringOp_commute _ _ _).smul_left _

/-! ### The interaction range -/

/-- One site is the block of length one that starts there. -/
private theorem singleton_eq_block {N : ℕ} (j : Fin N) :
    ({j} : Finset (Fin N)) = block j (Nat.succ_le_of_lt j.pos) := by
  ext i
  simp only [Finset.mem_singleton, block, Finset.mem_map, Finset.mem_univ, true_and,
    Chain.shift_apply]
  constructor
  · rintro rfl
    exact ⟨0, Fin.ext (by simp)⟩
  · rintro ⟨a, rfl⟩
    exact Fin.ext (by simp)

/-- The field terms act on one site each. -/
private theorem hamiltonian_mem_rangeLE_one (p : Parameters) (hJ : freeSpins p) {t : ℝ}
    {u : Fin 3 → ℝ} (hb : ∀ i, p.b i = t * u i) (N : ℕ) :
    hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 2) .periodic N 1 := by
  rw [hamiltonian_eq p hJ hb]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
  rw [singleton_eq_block]
  exact stringOp_block_mem_rangeLE _ _ _ le_rfl

/-- A nonzero field puts the one-site string on the first site into the Hamiltonian, and
a string on one site is not of range zero. -/
private theorem hamiltonian_notMem_rangeLE_zero (p : Parameters) (hJ : freeSpins p) {t : ℝ}
    {u : Fin 3 → ℝ} {α : Fin 3} (ht : t ≠ 0) (hα : u α ≠ 0) (hb : ∀ i, p.b i = t * u i)
    {N : ℕ} (hN : 0 < N) :
    hamiltonian .periodic p N ∉ Chain.rangeLE (Fin 2) .periodic N 0 := by
  intro mem
  let first : Fin N := ⟨0, hN⟩
  have zero := PauliWord.coeff_eq_zero_of_not_within mem (axisWord α {first})
    fun h => absurd (card_le_of_within h) (by simp)
  rw [hamiltonian_eq p hJ hb, PauliWord.coeff_smul, coeff_sum] at zero
  simp only [coeff_stringOp, Finset.singleton_inj, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.card_singleton, pow_one] at zero
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (Complex.ofReal_ne_zero.mpr hα) zero

/-- The Hamiltonian is a multiple `t` of the sum of the component along an axis `u`, and
its interaction range is zero at zero field and one in a nonzero field. -/
private theorem axis_form (p : Parameters) (hJ : freeSpins p) :
    ∃ (t : ℝ) (u : Fin 3 → ℝ) (α : Fin 3), u α ≠ 0 ∧ (∀ i, p.b i = t * u i) ∧
      IsInteractionRange (family .periodic p) (if p.b = 0 then 0 else 1) := by
  by_cases field : p.b = 0
  · have hb (i : Fin 3) : p.b i = (0 : ℝ) * (![0, 0, 1] : Fin 3 → ℝ) i := by simp [field]
    refine ⟨0, ![0, 0, 1], 2, by simp, hb, ?_⟩
    rw [ite_eq_left field]
    refine zero_interaction_range fun N _ => ?_
    change hamiltonian .periodic p N = 0
    rw [hamiltonian_eq p hJ hb, Complex.ofReal_zero, zero_smul]
  · obtain ⟨α, hα⟩ := Function.ne_iff.mp field
    have hb (i : Fin 3) : p.b i = (1 : ℝ) * p.b i := (one_mul _).symm
    refine ⟨1, p.b, α, hα, hb, ?_⟩
    rw [ite_eq_right field]
    refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE_one p hJ hb N⟩, ?_⟩
    rintro s ⟨threshold, eventually⟩
    by_contra small
    obtain rfl : s = 0 := by omega
    have large : (2 : ℕ) ≤ max 2 threshold := le_max_left 2 threshold
    exact hamiltonian_notMem_rangeLE_zero p hJ one_ne_zero hα hb (by omega)
      (eventually _ large (le_max_right 2 threshold))

/-! ### The witness -/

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

/-- The product of the axis component over the first three sites has exact range three on
every ring of at least three sites. -/
private theorem threeString_hasExactRange {N : ℕ} {u : Fin 3 → ℝ} {α : Fin 3} (hα : u α ≠ 0)
    (hN : 3 ≤ N) :
    HasExactRange .periodic (stringOp (axisMatrix u) (firstSites N 3)) 3 := by
  rw [firstSites_eq_block (by omega : 0 < N) hN]
  refine ⟨stringOp_block_mem_rangeLE _ _ hN le_rfl, fun s mem => ?_⟩
  by_contra small
  exact stringOp_notMem_rangeLE hα (by rw [card_block]; omega) mem

end FreeSpins

open Lean4QIntegrability.SpinHalfNearestNeighbor Lean4QIntegrability.NoHigherLocalCharges
open FreeSpins

/-- Free spins in a uniform field on a ring have a local conserved quantity above their
interaction range at arbitrarily large lengths: the product of the field-axis component
over the first three sites, of exact range three, against an interaction range of zero at
zero field and one in a nonzero field. At zero field any axis serves. -/
public theorem periodicFreeSpins :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 2, Nat.le_add_left 2 M, Nat.le_add_right M 2⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    obtain ⟨t, u, α, hα, hb, range⟩ := axis_form p hp
    have above : (if p.b = 0 then 0 else 1) < 3 := by split <;> norm_num
    refine not_of_cofinal_charges range above fun B => ?_
    have size : (2 : ℕ) ≤ max 6 B := (by norm_num : 2 ≤ 6).trans (le_max_left 6 B)
    have three := threeString_hasExactRange (u := u) hα
      ((by norm_num : 3 ≤ 6).trans (le_max_left 6 B))
    exact ⟨max 6 B, size, le_max_right 6 B, stringOp (axisMatrix u) (firstSites (max 6 B) 3),
      ⟨three.1, hamiltonian_commute p hp hb _⟩, fun mem => absurd (three.2 mem) (by omega)⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
