module

public import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Examples
public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Shared bond-density, three-site embedding, and strict-part lemmas for the commuting-bond
`ReshetikhinCondition` and `GeneralizedReshetikhinCondition` witnesses on periodic
`SpinHalfNearestNeighbor` chains. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)

/-- The spin matrix `∑ α, u α • σ_α`. -/
noncomputable def axisMatrix (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α, (u α : ℂ) • (axis α).matrix

theorem axisMatrix_isHermitian (u : Fin 3 → ℝ) : (axisMatrix u).IsHermitian := by
  rw [Matrix.IsHermitian, axisMatrix, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_smul, (Pauli.matrix_isHermitian _).eq, Complex.star_def,
    Complex.conj_ofReal]

theorem trace_axisMatrix (u : Fin 3 → ℝ) : (axisMatrix u).trace = 0 := by
  have htr (α : Fin 3) : (axis α).matrix.trace = 0 := by
    fin_cases α <;> simp [axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two]
  simp [axisMatrix, Matrix.trace_sum, Matrix.trace_smul, htr]

theorem trace_axis_mul (u : Fin 3 → ℝ) (α : Fin 3) :
    ((axis α).matrix * axisMatrix u).trace = 2 * (u α : ℂ) := by
  fin_cases α <;>
    simp [axisMatrix, axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
  · ring
  · linear_combination (-2 * (u 1 : ℂ)) * Complex.I_sq
  · ring

/-- The Hermitian generating bond density obtained by placing the full uniform field on site `0`. -/
noncomputable def fieldBondDensity (p : Parameters) : Op (Fin 2) (Fin 2) :=
  bondDensity p + Op.site (axisMatrix p.b) 0

theorem embed_shift_site_zero {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.embed (Chain.shift j h₂) (Op.site M 0) = Op.site M j := by
  have h0 : Chain.shift j h₂ 0 = j :=
    Fin.ext (by simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt j.isLt])
  have h01 : Chain.shift j h₂ 1 ≠ j := fun heq =>
    (Chain.shift j h₂).injective.ne (by decide : (1 : Fin 2) ≠ 0) (heq.trans h0.symm)
  ext s t
  simp only [Op.embed_apply, Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.comp_apply,
    h0, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  by_cases hall : ∀ i : Fin N, i ≠ j → s i = t i
  · have hc : ∀ i : Fin N, (∀ a : Fin 2, Chain.shift j h₂ a ≠ i) → s i = t i :=
      fun i hi => hall i fun h => hi 0 (h0.trans h.symm)
    have h1 : s (Chain.shift j h₂ 1) = t (Chain.shift j h₂ 1) := hall _ h01
    rw [ite_eq_left hc, h1, Matrix.one_apply_eq, mul_one,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hprod : ∏ i ∈ Finset.univ.erase j,
        Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j M i (s i) (t i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
          hall i (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
    rw [hprod, mul_one]
  · push Not at hall
    obtain ⟨i, hij, hne⟩ := hall
    symm
    have hr : ∏ k : Fin N,
        Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j M k (s k) (t k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Function.update_of_ne hij, Matrix.one_apply_ne hne])
    rw [hr]
    by_cases hi1 : i = Chain.shift j h₂ 1
    · rw [hi1] at hne
      split_ifs
      · rw [Matrix.one_apply_ne hne, mul_zero]
      · rfl
    · have hnc : ¬ ∀ k : Fin N, (∀ a : Fin 2, Chain.shift j h₂ a ≠ k) → s k = t k := fun hc =>
        hne (hc i fun a ha => by
          match a with
          | 0 => exact hij (ha.symm.trans h0)
          | 1 => exact hi1 ha.symm)
      rw [ite_eq_right hnc]

theorem fieldBondDensity_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (fieldBondDensity p) := by
  refine ⟨?_, ?_⟩
  · refine (bondDensity_isHermitian p).add ?_
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp [(axisMatrix_isHermitian p.b).eq]
  · intro N _ h₂
    change Chain.translationSum .periodic h₂ (bondDensity p + Op.site (axisMatrix p.b) 0) =
      hamiltonian .periodic p N
    rw [hamiltonian, dite_eq_left h₂, Chain.translationSum, Chain.translationSum]
    simp only [Boundary.starts, Op.embed_add, Finset.sum_add_distrib, embed_shift_site_zero h₂]
    congr 1
    have hsite (j : Fin N) :
        Op.site (axisMatrix p.b) j = ∑ α, (p.b α : ℂ) • Op.site (axis α).matrix j := by
      ext s t
      have entry (A : Matrix (Fin 2) (Fin 2) ℂ) : Op.site A j s t =
          A (s j) (t j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (s i) (t i) := by
        rw [Op.site, Op.tensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, entry, axisMatrix,
        Finset.sum_mul, mul_assoc]
    simp_rw [hsite, Finset.smul_sum]
    rw [Finset.sum_comm]

theorem leftBond_tensor (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    leftBond (Op.tensor ![A, B]) = Op.tensor ![A, B, 1] := by
  ext s t
  simp only [leftBond, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.prod_univ_three,
    Function.comp_apply]
  have hshift0 : Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) 0 = 0 := by decide
  have hshift1 : Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) 1 = 1 := by decide
  rw [hshift0, hshift1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  split_ifs with hc
  · have h2 : s 2 = t 2 := hc 2 fun a => by fin_cases a <;> decide
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) (s 2) (t 2) = 1 by rw [h2, Matrix.one_apply_eq], mul_one]
  · have h2 : s 2 ≠ t 2 := fun h2 => hc fun i hi => by
      match i with
      | 0 => exact absurd hshift0 (hi 0)
      | 1 => exact absurd hshift1 (hi 1)
      | 2 => exact h2
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) (s 2) (t 2) = 0 by exact Matrix.one_apply_ne h2, mul_zero]

theorem rightBond_tensor (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    rightBond (Op.tensor ![A, B]) = Op.tensor ![1, A, B] := by
  ext s t
  simp only [rightBond, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.prod_univ_three,
    Function.comp_apply]
  have hshift0 : Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) 0 = 1 := by decide
  have hshift1 : Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) 1 = 2 := by decide
  rw [hshift0, hshift1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  split_ifs with hc
  · have h0 : s 0 = t 0 := hc 0 fun a => by fin_cases a <;> decide
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) (s 0) (t 0) = 1 by rw [h0, Matrix.one_apply_eq], one_mul]
  · have h0 : s 0 ≠ t 0 := fun h0 => hc fun i hi => by
      match i with
      | 0 => exact h0
      | 1 => exact absurd hshift0 (hi 0)
      | 2 => exact absurd hshift1 (hi 1)
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) (s 0) (t 0) = 0 by exact Matrix.one_apply_ne h0, zero_mul, zero_mul]

theorem tensor_three_commute {A B C D E F : Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : Commute A D) (h1 : Commute B E) (h2 : Commute C F) :
    Commute (Op.tensor ![A, B, C]) (Op.tensor ![D, E, F]) := by
  rw [Commute, SemiconjBy, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  fin_cases i
  · exact h0.eq
  · exact h1.eq
  · exact h2.eq

theorem strictPart_fieldBond_rankOne {c : ℝ} {u b : Fin 3 → ℝ} :
    strictPart ((c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] + Op.site (axisMatrix b) 0) =
      (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] := by
  have hu0 := trace_axisMatrix u
  have hb0 := trace_axisMatrix b
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hu0 hb0
  have hu1 : axisMatrix u 1 1 = -axisMatrix u 0 0 := eq_neg_of_add_eq_zero_right hu0
  have hb1 : axisMatrix b 1 1 = -axisMatrix b 0 0 := eq_neg_of_add_eq_zero_right hb0
  let M : Op (Fin 2) (Fin 2) :=
    (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] + Op.site (axisMatrix b) 0
  have htr : M.trace = 0 := by
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun s => (s 0, s 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun s => by funext i; match i with | 0 => rfl | 1 => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_equiv e _ (fun p => M ![p.1, p.2] ![p.1, p.2])
        (fun s => by dsimp [e]; congr 1 <;> exact (e.left_inv s).symm),
      Fintype.sum_prod_type]
    simp only [M, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Op.tensor_apply, Op.site, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_eq, hu1, hb1]
    ring
  change strictPart M = (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u]
  ext s t
  simp only [strictPart, htr, zero_div, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Op.site, Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_two,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.cast_ofNat]
  simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Op.tensor_apply, Op.site,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  generalize s 0 = a0
  generalize s 1 = a1
  generalize t 0 = b0
  generalize t 1 = b1
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [hu1, hb1] <;>
    ring

/-- Factor any symmetric rank-one exchange matrix as `p.J k l = c * u k * u l`. -/
theorem rankOne_factor {p : Parameters} (hsymm : symmetricExchange p) (hrank : p.J.rank = 1) :
    ∃ (c : ℝ) (u : Fin 3 → ℝ) (α : Fin 3), c ≠ 0 ∧ u α ≠ 0 ∧
      ∀ k l, p.J k l = c * u k * u l := by
  have sym : ∀ i j, p.J i j = p.J j i := symmetric_iff_entries.mp hsymm
  have minors := rank_le_one_iff_minors.mp hrank.le
  obtain ⟨i, j, entry⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
  have hdiag : p.J i i ≠ 0 := by
    intro zero
    have e := minors i j i j
    rw [zero, zero_mul, sym j i] at e
    exact entry (mul_self_eq_zero.mp e.symm)
  refine ⟨1 / p.J i i, fun k => p.J i k, i, one_div_ne_zero hdiag, hdiag, fun k l => ?_⟩
  have e := minors i k i l
  rw [sym k i] at e
  field_simp
  linear_combination e

theorem bondDensity_eq_rankOne {p : Parameters} {c : ℝ} {u : Fin 3 → ℝ}
    (hJ : ∀ k l, p.J k l = c * u k * u l) :
    bondDensity p = (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] := by
  ext s t
  simp only [bondDensity, PauliString.toOp, axisMatrix, hJ, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_three, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
  ring

theorem rankOneSymmetric_applicable_gr {p : Parameters}
    (hsymm : symmetricExchange p) (hrank : p.J.rank = 1) :
    GeneralizedReshetikhinCondition.criterion.applicable (periodic.family p) := by
  obtain ⟨c, u, α, hc, hα, hJ⟩ := rankOne_factor hsymm hrank
  have hdens := fieldBondDensity_isBondDensity p
  have hstrict : strictPart (fieldBondDensity p) =
      (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] := by
    rw [fieldBondDensity, bondDensity_eq_rankOne hJ, strictPart_fieldBond_rankOne]
  have hne : strictPart (fieldBondDensity p) ≠ 0 := by
    rw [hstrict]
    intro hzero
    have htr := congrArg (fun M : Op (Fin 2) (Fin 2) =>
      (Op.tensor ![(axis α).matrix, (axis α).matrix] * M).trace) hzero
    simp only [mul_zero, Matrix.trace_zero, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Op.tensor_mul] at htr
    have ht : (Op.tensor fun i : Fin 2 => ![(axis α).matrix, (axis α).matrix] i *
        ![axisMatrix u, axisMatrix u] i).trace =
        ((axis α).matrix * axisMatrix u).trace * ((axis α).matrix * axisMatrix u).trace := by
      let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun s => (s 0, s 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun s => by funext i; match i with | 0 => rfl | 1 => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      let Q : Matrix (Fin 2) (Fin 2) ℂ := (axis α).matrix * axisMatrix u
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Fintype.sum_equiv e _ (fun p => Q p.1 p.1 * Q p.2 p.2) (fun s => by
            simp [e, Q, Op.tensor_apply, Fin.prod_univ_two]),
        Fintype.sum_prod_type]
      simp only [Q, Fin.sum_univ_two]
      ring
    rw [ht, trace_axis_mul] at htr
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα))) htr
  refine ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, fun N hN => ?_,
    fieldBondDensity p, hdens, hne⟩
  refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
  have h2 : 2 ≤ N := hN
  rw [← hdens.2 N hN h2]
  exact HokkyoNonintegrability.translationInvariant_sum h2 (fieldBondDensity p)

theorem rankOneSymmetric_not_gr {p : Parameters}
    (hsymm : symmetricExchange p) (hrank : p.J.rank = 1) :
    ¬ GeneralizedReshetikhinCondition.criterion.property (periodic.family p) := by
  obtain ⟨c, u, _, _, _, hJ⟩ := rankOne_factor hsymm hrank
  have hdens := fieldBondDensity_isBondDensity p
  have hstrict : strictPart (fieldBondDensity p) =
      (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] := by
    rw [fieldBondDensity, bondDensity_eq_rankOne hJ, strictPart_fieldBond_rankOne]
  have hcomm : Commute (leftBond (strictPart (fieldBondDensity p)))
      (rightBond (strictPart (fieldBondDensity p))) := by
    rw [hstrict, leftBond, rightBond, Op.embed_smul, Op.embed_smul]
    change Commute ((c : ℂ) • leftBond (Op.tensor ![axisMatrix u, axisMatrix u]))
      ((c : ℂ) • rightBond (Op.tensor ![axisMatrix u, axisMatrix u]))
    rw [leftBond_tensor, rightBond_tensor]
    exact ((tensor_three_commute (Commute.one_right _) rfl (Commute.one_left _)).smul_left _).smul_right _
  exact GeneralizedReshetikhinCondition.not_of_commuting_strict
    (fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩) hdens hcomm

def ezOuter : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]

theorem ezOuter_isSymm : ezOuter.IsSymm :=
  symmetric_iff_entries.mpr fun i j => by simp [ezOuter, Matrix.vecMulVec_apply, mul_comm]

theorem ezOuter_rank : ezOuter.rank = 1 := by
  have upper : ezOuter.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have lower : 0 < ezOuter.rank :=
    rank_pos_iff_entry.mpr ⟨2, 2, by simp [ezOuter, Matrix.vecMulVec_apply]⟩
  omega

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily
