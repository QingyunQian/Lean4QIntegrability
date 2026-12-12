module

public import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Basic
public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
public import Lean4QIntegrability.Criteria.ThreeLocalConservedQuantity.Basic
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniqueness of the strict two-site projection of any bond density generating a periodic
uniform nearest-neighbor spin-1/2 chain, and resulting out-of-scope (`not_applicable`) lemmas
for `freeSpins` and symmetric rank-one (Ising) exchange. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.HokkyoNonintegrability (IsStrictPart Orthogonal InjectiveInteraction)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
  (hokkyoDensity hokkyoDensity_isBondDensity hokkyoDensity_isStrictPart)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (embed_shift_word coeff_sum_placed_self coeff_sum_placed_ne)

private theorem expand_pauli (X : Op (Fin 2) (Fin 2)) :
    X = ∑ w : PauliWord 2, w.coeff X • w.matrix := by
  have hmem : X ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all 2]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    rw [Finset.sum_eq_single v]
    · simp [PauliWord.coeff_matrix]
    · intro w _ hw
      simp [PauliWord.coeff_matrix, hw]
    · intro h
      exact absurd (Finset.mem_univ v) h
  · simp [PauliWord.coeff]
  · intro x y _ _ hx hy
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [PauliWord.coeff_add, add_smul]
  · intro c x _ hx
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [PauliWord.coeff_smul, smul_smul]

private theorem strictPart_add (A B : Op (Fin 2) (Fin 2)) :
    strictPart (A + B) = strictPart A + strictPart B := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_add,
    Finset.sum_add_distrib, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_smul (c : ℂ) (A : Op (Fin 2) (Fin 2)) :
    strictPart (c • A) = c • strictPart A := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_smul,
    ← Finset.mul_sum, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_zero : strictPart (0 : Op (Fin 2) (Fin 2)) = 0 := by
  simpa using strictPart_smul 0 0

private theorem strictPart_sum {ι : Type*} (s : Finset ι) (f : ι → Op (Fin 2) (Fin 2)) :
    strictPart (∑ i ∈ s, f i) = ∑ i ∈ s, strictPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [strictPart_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, strictPart_add, ih]

private theorem trace_pauli (a : Pauli) : a.matrix.trace = if a = .I then 2 else 0 := by
  cases a <;> simp [Pauli.matrix, Matrix.trace, Fin.sum_univ_two]

private theorem strictPart_pauli (v : PauliWord 2) :
    strictPart v.matrix = if v 0 ≠ .I ∧ v 1 ≠ .I then v.matrix else 0 := by
  have htr₂ : (Matrix.of fun x y : Fin 2 => ∑ z : Fin 2, v.matrix ![x, z] ![y, z]) =
      (v 1).matrix.trace • (v 0).matrix := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, PauliWord.matrix, PauliString.toOp,
      Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have htr₁ : (Matrix.of fun x y : Fin 2 => ∑ z : Fin 2, v.matrix ![z, x] ![z, y]) =
      (v 0).matrix.trace • (v 1).matrix := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, PauliWord.matrix, PauliString.toOp,
      Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have htr : v.matrix.trace = (v 0).matrix.trace * (v 1).matrix.trace := by
    have := PauliWord.trace_matrix v
    simp only [trace_pauli]
    by_cases h0 : v 0 = .I <;> by_cases h1 : v 1 = .I
    · have hall : ∀ i : Fin 2, v i = .I := fun i => by fin_cases i <;> assumption
      simp [this, hall]; norm_num
    · have hne : ¬ ∀ i : Fin 2, v i = .I := fun h => h1 (h 1)
      simp [this, hne, h1]
    · have hne : ¬ ∀ i : Fin 2, v i = .I := fun h => h0 (h 0)
      simp [this, hne, h0]
    · have hne : ¬ ∀ i : Fin 2, v i = .I := fun h => h0 (h 0)
      simp [this, hne, h0]
  have hI : Pauli.I.matrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hsite0 : v 1 = .I → Op.site (v 0).matrix (0 : Fin 2) = v.matrix := fun h1 => by
    ext s t
    simp [Op.site, Op.tensor_apply, PauliWord.matrix, PauliString.toOp, Fin.prod_univ_two, h1, hI]
  have hsite1 : v 0 = .I → Op.site (v 1).matrix (1 : Fin 2) = v.matrix := fun h0 => by
    ext s t
    simp [Op.site, Op.tensor_apply, PauliWord.matrix, PauliString.toOp, Fin.prod_univ_two, h0, hI]
  have hone : v 0 = .I → v 1 = .I → (1 : Op (Fin 2) (Fin 2)) = v.matrix := fun h0 h1 => by
    ext s t
    simp only [Matrix.one_apply, PauliWord.matrix, PauliString.toOp, Op.tensor_apply,
      Fin.prod_univ_two, h0, h1, hI]
    by_cases hs : s = t
    · subst hs; simp
    · have : ¬ (s 0 = t 0 ∧ s 1 = t 1) := fun ⟨e0, e1⟩ =>
        hs (funext fun i => by match i with | 0 => exact e0 | 1 => exact e1)
      by_cases e0 : s 0 = t 0
      · have e1 : s 1 ≠ t 1 := fun e1 => this ⟨e0, e1⟩
        simp [hs, e0, e1]
      · simp [hs, e0]
  have hsmul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
      Op.site (c • M) i = c • Op.site M i := by
    ext s t
    fin_cases i <;>
      simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_assoc, mul_left_comm]
  unfold strictPart
  dsimp only
  rw [htr₂, htr₁, htr, trace_pauli (v 0), trace_pauli (v 1), hsmul, hsmul]
  by_cases h0 : v 0 = .I <;> by_cases h1 : v 1 = .I
  · rw [ite_eq_left h0, ite_eq_left h1, hsite0 h1, hsite1 h0, hone h0 h1, ite_eq_right (by tauto)]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [ite_eq_left h0, ite_eq_right h1, hsite1 h0, ite_eq_right (by tauto)]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [ite_eq_right h0, ite_eq_left h1, hsite0 h1, ite_eq_right (by tauto)]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  · simp [h0, h1]

private theorem isStrictPart_strictPart (h : Op (Fin 2) (Fin 2)) :
    IsStrictPart h (strictPart h) := by
  refine ⟨?_, ?_⟩
  · have hrew : h - strictPart h =
        ∑ w : PauliWord 2, (w.coeff h • w.matrix - strictPart (w.coeff h • w.matrix)) := by
      conv_lhs => rw [expand_pauli h]
      rw [strictPart_sum, Finset.sum_sub_distrib]
    rw [hrew]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [strictPart_smul, strictPart_pauli]
    split_ifs with hw
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [smul_zero, sub_zero]
      refine Submodule.smul_mem _ _ (PauliWord.mem_rangeLE ?_)
      right
      by_cases h0 : w 0 = .I
      · refine ⟨1, fun i hi => ⟨0, by decide, ?_⟩⟩
        match i with
        | 0 => exact absurd h0 hi
        | 1 => decide
      · have h1 : w 1 = .I := by tauto
        refine ⟨0, fun i hi => ⟨0, by decide, ?_⟩⟩
        match i with
        | 0 => decide
        | 1 => exact absurd h1 hi
  · intro T hT
    rw [Orthogonal, expand_pauli h, strictPart_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [strictPart_smul, strictPart_pauli]
    split_ifs with hw
    · have hnot : ¬ w.Within 1 := by
        rintro (allI | ⟨s, hs⟩)
        · exact hw.1 (allI 0)
        · obtain ⟨d0, hd0, e0⟩ := hs 0 hw.1
          obtain ⟨d1, hd1, e1⟩ := hs 1 hw.2
          have : d0 = 0 := by omega
          have : d1 = 0 := by omega
          subst_vars
          exact absurd (e0.trans e1.symm) (by decide)
      have hzero := PauliWord.coeff_eq_zero_of_not_within hT w hnot
      have htr0 : (w.matrix * T).trace = 0 := by
        simpa [PauliWord.coeff, div_eq_zero_iff] using hzero
      have hwh : w.matrix.conjTranspose = w.matrix := PauliString.toOp_isHermitian w
      have hstar : (T.conjTranspose * w.matrix).trace = star (w.matrix * T).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hwh]
      rw [Matrix.mul_smul, Matrix.trace_smul, hstar, htr0, star_zero, smul_zero]
    · simp

private theorem isStrictPart_unique {h u v : Op (Fin 2) (Fin 2)}
    (hu : IsStrictPart h u) (hv : IsStrictPart h v) : u = v := by
  have hmem : u - v ∈ Chain.rangeLE (Fin 2) .periodic 2 1 := by
    have : u - v = (h - v) - (h - u) := by abel
    rw [this]
    exact Submodule.sub_mem _ hv.1 hu.1
  have horth : ((u - v).conjTranspose * (u - v)).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hu.2 _ hmem, hv.2 _ hmem, sub_self]
  have hre : ∑ s : Fin 2 → Fin 2, ∑ t : Fin 2 → Fin 2, Complex.normSq ((u - v) t s) = 0 := by
    have hr := congrArg Complex.re horth
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.zero_re] at hr
    have hterm (z : ℂ) : (star z * z).re = Complex.normSq z := by simp [Complex.normSq_apply]
    simpa only [hterm] using hr
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _] at hre
  ext t s
  have hts := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp
    (hre s (Finset.mem_univ s)) t (Finset.mem_univ t)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hts)

private theorem full_coeff_of_translationSum_three (A : Op (Fin 2) (Fin 2)) (w : PauliWord 2)
    (hw : ∀ d : Fin 2, w d ≠ .I) :
    (placed (0 : Fin 3) w).coeff (Chain.translationSum .periodic (by decide : 2 ≤ 3) A) =
      w.coeff A := by
  conv_lhs => rw [expand_pauli A]
  simp only [Chain.translationSum, Boundary.starts, Op.embed_sum, Op.embed_smul, embed_shift_word]
  rw [Finset.sum_comm, PauliWord.coeff_sum, Finset.sum_eq_single w]
  · rw [← Finset.smul_sum, PauliWord.coeff_smul,
      coeff_sum_placed_self (by decide) (by decide) rfl hw, mul_one]
  · intro v _ hvw
    rw [← Finset.smul_sum, PauliWord.coeff_smul]
    by_cases hv : ∀ d : Fin 2, v d ≠ .I
    · rw [coeff_sum_placed_ne (by decide) (by decide) rfl hv hvw.symm, mul_zero]
    · suffices h0 : (placed (0 : Fin 3) w).coeff (∑ j : Fin 3, (placed j v).matrix) = 0 by
        rw [h0, mul_zero]
      rw [PauliWord.coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [PauliWord.coeff_matrix]
      have hne : placed (0 : Fin 3) w ≠ placed j v := by
        intro heq
        have hcount (u : PauliWord 2) (s : Fin 3) :
            (Finset.univ.filter fun k : Fin 3 => placed s u k ≠ .I).card =
              (Finset.univ.filter fun d : Fin 2 => u d ≠ .I).card := by
          have hs0 : Chain.offset s 0 = s := by fin_cases s <;> decide
          have hs01 : Chain.offset s 1 ≠ s := by fin_cases s <;> decide
          refine Finset.card_bij (fun k _ => if k = s then (0 : Fin 2) else 1) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            by_cases hks : k = s
            · rw [ite_eq_left hks]
              rw [hks] at hk
              have hat := placed_at s u (by decide) 0
              rw [Fin.val_zero, hs0] at hat
              exact hat ▸ hk
            · rw [ite_eq_right hks]
              by_cases hk1 : k = Chain.offset s 1
              · rw [hk1] at hk
                have hat := placed_at s u (by decide) 1
                simpa using hat ▸ hk
              · exfalso
                exact hk (placed_miss s u k fun d hd => by
                  fin_cases d
                  · exact hks (by simpa [Chain.shift_apply, hs0] using hd)
                  · exact hk1 (by simpa [Chain.shift_apply] using hd))
          · intro k₁ hk₁ k₂ hk₂ he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
            have hmem (k : Fin 3) (hk : placed s u k ≠ .I) : k = s ∨ k = Chain.offset s 1 := by
              by_contra hneither
              push Not at hneither
              exact hk (placed_miss s u k fun d hd => by
                fin_cases d
                · exact hneither.1 (by simpa [Chain.shift_apply, hs0] using hd)
                · exact hneither.2 (by simpa [Chain.shift_apply] using hd))
            rcases hmem k₁ hk₁ with e1 | e1 <;> rcases hmem k₂ hk₂ with e2 | e2
            · exact e1.trans e2.symm
            · simp [e1, e2, hs01] at he
            · simp [e1, e2, hs01] at he
            · exact e1.trans e2.symm
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
            refine ⟨Chain.offset s d.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [placed_at s u (by decide) d]; exact hd
            · match d with
              | 0 => simp [hs0]
              | 1 => simp [hs01]
        have hc := congrArg (fun f : PauliWord 3 => (Finset.univ.filter fun k => f k ≠ .I).card) heq
        rw [hcount w 0, hcount v j] at hc
        have hw2 : (Finset.univ.filter fun d : Fin 2 => w d ≠ .I).card = 2 := by
          rw [Finset.filter_true_of_mem fun d _ => hw d]; decide
        push Not at hv
        obtain ⟨d, hd⟩ := hv
        have hvlt : (Finset.univ.filter fun d' : Fin 2 => v d' ≠ .I).card < 2 :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨d, Finset.mem_univ d, not_not.mpr hd⟩)
        omega
      simp [hne]
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- Every bond density generating a periodic `SpinHalfNearestNeighbor` family has explicit
strict two-site projection equal to `bondDensity p`. -/
public theorem strictPart_eq_bondDensity (p : Parameters) {h : Op (Fin 2) (Fin 2)}
    (hdens : ReshetikhinCondition.IsBondDensity (periodic.family p) h) :
    strictPart h = bondDensity p := by
  have hcanon : strictPart (hokkyoDensity p) = bondDensity p :=
    isStrictPart_unique (isStrictPart_strictPart _) (hokkyoDensity_isStrictPart p)
  have h3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) h =
      Chain.translationSum .periodic (by decide : 2 ≤ 3) (hokkyoDensity p) :=
    (hdens.2 3 (by change 2 ≤ 3; decide) (by decide)).trans
      ((hokkyoDensity_isBondDensity p).2 3 (by change 2 ≤ 3; decide) (by decide)).symm
  rw [expand_pauli h, ← hcanon, expand_pauli (hokkyoDensity p), strictPart_sum, strictPart_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [strictPart_smul, strictPart_smul, strictPart_pauli]
  split_ifs with hw
  · have hfull : ∀ d : Fin 2, w d ≠ .I := fun d => by match d with | 0 => exact hw.1 | 1 => exact hw.2
    have hc := congrArg (placed (0 : Fin 3) w).coeff h3
    rw [full_coeff_of_translationSum_three h w hfull,
      full_coeff_of_translationSum_three (hokkyoDensity p) w hfull] at hc
    rw [hc]
  · simp

/-- Any Hilbert–Schmidt strict part `u` of any bond density generating `periodic.family p`
equals `bondDensity p`. -/
public theorem eq_bondDensity_of_isStrictPart (p : Parameters) {h u : Op (Fin 2) (Fin 2)}
    (hdens : ReshetikhinCondition.IsBondDensity (periodic.family p) h)
    (hu : IsStrictPart h u) : u = bondDensity p :=
  (isStrictPart_unique hu (isStrictPart_strictPart h)).trans (strictPart_eq_bondDensity p hdens)

public theorem bondDensity_eq_zero_of_freeSpins {p : Parameters} (hp : freeSpins p) :
    bondDensity p = 0 := by
  have hJ : p.J = 0 := hp
  simp [bondDensity, hJ]

public theorem freeSpins_not_hokkyo {p : Parameters} (hp : freeSpins p) :
    ¬ HokkyoNonintegrability.criterion.applicable (periodic.family p) := by
  rintro ⟨_, _, _, h, u, hdens, hu, hinj, _⟩
  have hzero : u = 0 :=
    (eq_bondDensity_of_isStrictPart p hdens hu).trans (bondDensity_eq_zero_of_freeSpins hp)
  exact Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.strictPart_ne_zero
    le_rfl hinj hzero

private noncomputable def axisMatrix (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α, (u α : ℂ) • (axis α).matrix

private theorem trace_axisMatrix (u : Fin 3 → ℝ) : (axisMatrix u).trace = 0 := by
  have htr (α : Fin 3) : (axis α).matrix.trace = 0 := by
    fin_cases α <;> simp [axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two]
  simp [axisMatrix, Matrix.trace_sum, Matrix.trace_smul, htr]

private theorem axisMatrix_ne_zero {u : Fin 3 → ℝ} {α : Fin 3} (hα : u α ≠ 0) :
    axisMatrix u ≠ 0 := by
  intro hzero
  have hmul : ((axis α).matrix * axisMatrix u).trace = 2 * (u α : ℂ) := by
    fin_cases α <;>
      simp [axisMatrix, axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
    · ring
    · linear_combination (-2 * (u 1 : ℂ)) * Complex.I_sq
    · ring
  rw [hzero, mul_zero, Matrix.trace_zero] at hmul
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα) hmul.symm

/-- Every symmetric rank-one coupling matrix lacks endpoint injectivity, so
`HokkyoNonintegrability` never applies regardless of the uniform magnetic field. -/
public theorem rankOneSymmetric_not_hokkyo {p : Parameters}
    (hsymm : symmetricExchange p) (hrank : p.J.rank = 1) :
    ¬ HokkyoNonintegrability.criterion.applicable (periodic.family p) := by
  have sym : ∀ i j, p.J i j = p.J j i := symmetric_iff_entries.mp hsymm
  have minors := rank_le_one_iff_minors.mp hrank.le
  obtain ⟨i, j, entry⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
  have hdiag : p.J i i ≠ 0 := by
    intro zero
    have e := minors i j i j
    rw [zero, zero_mul, sym j i] at e
    exact entry (mul_self_eq_zero.mp e.symm)
  let c : ℝ := 1 / p.J i i
  let u : Fin 3 → ℝ := fun k => p.J i k
  have hJ (k l : Fin 3) : p.J k l = c * u k * u l := by
    have e := minors i k i l
    rw [sym k i] at e
    dsimp [c, u]
    field_simp
    linear_combination e
  have hbond : bondDensity p = (c : ℂ) • Op.tensor fun _ : Fin 2 => axisMatrix u := by
    ext s t
    simp only [bondDensity, PauliString.toOp, axisMatrix, hJ, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.add_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_three, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
    ring
  rintro ⟨_, _, _, h, v, hdens, hv, hinj, _⟩
  have hveq : v = (c : ℂ) • Op.tensor fun _ : Fin 2 => axisMatrix u :=
    (eq_bondDensity_of_isStrictPart p hdens hv).trans hbond
  have hcomm0 : Commute (Op.tensor fun _ : Fin 2 => axisMatrix u) (Op.site (axisMatrix u) 0) := by
    rw [Commute, SemiconjBy, Op.site, Op.tensor_mul, Op.tensor_mul]
    congr 1
    funext k
    fin_cases k <;> simp
  have hcomm : Commute v (Op.site (axisMatrix u) 0) := hveq ▸ hcomm0.smul_left (c : ℂ)
  exact axisMatrix_ne_zero hdiag ((hinj (axisMatrix u) (trace_axisMatrix u)).1 hcomm)

/-- Helper rank-one symmetric exchange matrix `e_z e_zᵀ`. -/
public def ezOuter : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]

public theorem ezOuter_isSymm : ezOuter.IsSymm :=
  symmetric_iff_entries.mpr fun i j => by simp [ezOuter, Matrix.vecMulVec_apply, mul_comm]

public theorem ezOuter_rank : ezOuter.rank = 1 := by
  have upper : ezOuter.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have lower : 0 < ezOuter.rank :=
    rank_pos_iff_entry.mpr ⟨2, 2, by simp [ezOuter, Matrix.vecMulVec_apply]⟩
  omega

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable
