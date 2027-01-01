module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialColumns
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialFamilies
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Entries
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Periodic
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodic `GeneralizedReshetikhinCondition` proofs on ten integrable subdomains of
`SpinOneNearestNeighbor` (`hyc1`–`hyc6`, `zf`, `xxc`, `tlQ`, `kmz4`).

For any Hermitian bond operator `h₀ = bondDensity p + X ⊗ I + I ⊗ Y` satisfying the local
Reshetikhin identity `LocalIdentity h₀ K` together with a residual uniform single-site field `W`
commuting with `h₀` on every bond (`Commute (W ⊗ I + I ⊗ W) h₀`), the ring boost charge
`Q_N = i ∑_j [h₀,j, h₀,j+1]` commutes with `H_N` for every `N ≥ 4` and rewrites exactly as
`charge h₃ (bondDensity p) A` for the Hermitian two-site correction
`A = i ([u, I ⊗ X] + [Y ⊗ I, u] + I ⊗ [Y, X])`. Whenever `[leftBond h₀, rightBond h₀]` has a
nonzero matrix element between two three-site product states differing on all three sites,
`Q_N` has exact range three on every ring `N ≥ 6`, establishing both applicability and
satisfaction of `GeneralizedReshetikhinCondition`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open Lean4QIntegrability.HokkyoNonintegrability (translationInvariant_sum)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond
  leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (commute_embed_of_disjoint commute_translationSum_lie_bonds embed_leftBond embed_lie
   embed_rightBond next next_apply translationSum_lie_bonds)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (blockEntries gauged gauged_entries splitBond)
open scoped Matrix

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

private abbrev Site := Spin.Mat 2
private abbrev Bond := Op (Fin 3) (Fin 2)

/-! ### Strict two-site part of any periodic bond density -/

private theorem gen_trace (a : Fin 8) : (generator a).trace = 0 := by
  fin_cases a <;>
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, generator, Spin.sx, Spin.sy, Spin.sz,
      Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.diagonal_apply] <;>
    ring

private theorem pot_herm (p : Parameters) : (potential p).IsHermitian := by
  rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq, Complex.star_def, Complex.conj_ofReal]

private def canonDens (p : Parameters) : Bond :=
  bondDensity p + Op.site (potential p) 0

private theorem site_herm {n : ℕ} {A : Site} (hA : A.IsHermitian) (i : Fin n) :
    (Op.site A i).IsHermitian := by
  rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
  congr 1; funext j
  by_cases h : j = i <;> simp [Function.update, h, hA.eq]

private theorem canonDens_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (canonDens p) := by
  constructor
  · exact (bondDensity_isHermitian p).add (site_herm (pot_herm p) 0)
  · intro N _ hN
    change Chain.translationSum .periodic hN (bondDensity p + Op.site (potential p) 0) =
      hamiltonian .periodic p N
    simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib,
      hamiltonian, hN, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]

private theorem strictPart_add (A B : Bond) :
    strictPart (A + B) = strictPart A + strictPart B := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_add,
    Finset.sum_add_distrib, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_smul (c : ℂ) (A : Bond) :
    strictPart (c • A) = c • strictPart A := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_smul,
    ← Finset.mul_sum, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_zero : strictPart (0 : Bond) = 0 := by
  simpa using strictPart_smul 0 0

private theorem strictPart_sum {ι : Type*} (s : Finset ι) (f : ι → Bond) :
    strictPart (∑ i ∈ s, f i) = ∑ i ∈ s, strictPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [strictPart_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, strictPart_add, ih]

private theorem trace_t2 (A B : Site) : (Op.tensor ![A, B]).trace = A.trace * B.trace := by
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun s => (s 0, s 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun s => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  calc
    (Op.tensor ![A, B]).trace = ∑ s : Fin 2 → Fin 3, A (s 0) (s 0) * B (s 1) (s 1) := by
      simp [Matrix.trace, Matrix.diag_apply, Op.tensor_apply, Fin.prod_univ_two]
    _ = ∑ p : Fin 3 × Fin 3, A p.1 p.1 * B p.2 p.2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = A.trace * B.trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem strictPart_t2_traceless (A B : Site) (hA : A.trace = 0) (hB : B.trace = 0) :
    strictPart (Op.tensor ![A, B]) = Op.tensor ![A, B] := by
  have htr₂ : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.tensor ![A, B] ![x, z] ![y, z]) = 0 := by
    ext x y
    simp only [Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum]
    change A x y * B.trace = 0; rw [hB, mul_zero]
  have htr₁ : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.tensor ![A, B] ![z, x] ![z, y]) = 0 := by
    ext x y
    simp only [Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.sum_mul]
    change A.trace * B x y = 0; rw [hA, zero_mul]
  have htr : (Op.tensor ![A, B]).trace = 0 := by rw [trace_t2, hA, zero_mul]
  have hsite0 : Op.site (0 : Site) (0 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  have hsite1 : Op.site (0 : Site) (1 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  rw [strictPart, htr₂, htr₁, htr, hsite0, hsite1]; simp

private theorem strictPart_one : strictPart (1 : Bond) = 0 := by
  ext s t
  have htr : (1 : Bond).trace = 9 := by simp [Matrix.trace_one]
  have h1 : ∀ x y : Fin 3, (∑ z : Fin 3, (1 : Bond) ![x, z] ![y, z]) =
      if x = y then 3 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Matrix.one_apply_ne]; intro eq; exact hxy (congrFun eq 0)
  have h2 : ∀ x y : Fin 3, (∑ z : Fin 3, (1 : Bond) ![z, x] ![z, y]) =
      if x = y then 3 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Matrix.one_apply_ne]; intro eq; exact hxy (congrFun eq 1)
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, h1, h2, htr,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
  by_cases h0 : s 0 = t 0 <;> by_cases h1' : s 1 = t 1
  · have hst : s = t := funext fun i => by match i with | 0 => exact h0 | 1 => exact h1'
    subst hst; norm_num [Matrix.one_apply]
  · have hst : s ≠ t := fun eq => h1' (congrFun eq 1)
    simp [hst, h0, h1', Matrix.one_apply]
  · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
    simp [hst, h0, h1', Matrix.one_apply]
  · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
    simp [hst, h0, h1']

private theorem strictPart_site (M : Site) (j : Fin 2) : strictPart (Op.site M j) = 0 := by
  have htr0 : (Op.site M (0 : Fin 2)).trace = 3 * M.trace := by
    have eq : Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
      ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [eq, trace_t2, Matrix.trace_one, Fintype.card_fin]; ring
  have htr1 : (Op.site M (1 : Fin 2)).trace = 3 * M.trace := by
    have eq : Op.site M (1 : Fin 2) = Op.tensor ![1, M] := by
      ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [eq, trace_t2, Matrix.trace_one, Fintype.card_fin]; ring
  match j with
  | 0 =>
    have hA : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (0 : Fin 2) ![x, z] ![y, z]) =
        (3 : ℂ) • M := by
      ext x y; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    have hB : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (0 : Fin 2) ![z, x] ![z, y]) =
        M.trace • (1 : Site) := by
      ext x y
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
      · simp [hxy, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply_ne hxy]
    rw [strictPart, hA, hB, htr0]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
    by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1
    · have hst : s = t := funext fun i => by match i with | 0 => exact h0 | 1 => exact h1
      subst hst; simp; ring
    · have hst : s ≠ t := fun eq => h1 (congrFun eq 1)
      simp [hst, h0, h1]
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0]; ring
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0, h1]
  | 1 =>
    have hA : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (1 : Fin 2) ![x, z] ![y, z]) =
        M.trace • (1 : Site) := by
      ext x y
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
      · simp [hxy, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply_ne hxy]
    have hB : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (1 : Fin 2) ![z, x] ![z, y]) =
        (3 : ℂ) • M := by
      ext x y; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [strictPart, hA, hB, htr1]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
    by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1
    · have hst : s = t := funext fun i => by match i with | 0 => exact h0 | 1 => exact h1
      subst hst; simp; ring
    · have hst : s ≠ t := fun eq => h1 (congrFun eq 1)
      simp [hst, h1]; ring
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0, h1]
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0, h1]

private theorem strictPart_eq_zero_of_mem_rangeLE1 {T : Bond}
    (hT : T ∈ Chain.rangeLE (Fin 3) .periodic 2 1) : strictPart T = 0 := by
  induction hT using Submodule.span_induction with
  | mem X gen =>
    rcases gen with rfl | ⟨m, hm, short, j, _, Y, rfl⟩
    · exact strictPart_one
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp short with rfl | rfl
      · have hY : Op.embed (Chain.shift j hm) Y = Y ![] ![] • (1 : Bond) := by
          ext s t
          simp only [Op.embed_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hst : s = t
          · subst hst
            simp only [↓reduceIte, mul_one]
            exact congrArg₂ Y (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          · have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 0, Chain.shift j hm a ≠ i) → s i = t i :=
              fun h => hst (funext fun i => h i fun a => a.elim0)
            rw [ite_eq_right hnot, ite_eq_right hst, mul_zero]
        rw [hY, strictPart_smul, strictPart_one, smul_zero]
      · let M : Site := Matrix.of fun x y => Y ![x] ![y]
        have hY : Op.embed (Chain.shift j hm) Y = Op.site M j := by
          ext s t
          have hsh : ∀ a : Fin 1, Chain.shift j hm a = j := fun a => by
            match a with | 0 => simp [Chain.shift_apply, Chain.offset_zero]
          simp only [Op.embed_apply, Op.site, Op.tensor_apply, Fin.prod_univ_two, M]
          match j with
          | 0 =>
            by_cases h1 : s 1 = t 1
            · have hall : ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (0 : Fin 2) hm a ≠ i) → s i = t i := by
                intro i hi; match i with
                | 0 => exact absurd (hsh 0) (hi 0)
                | 1 => exact h1
              rw [ite_eq_left hall]
              simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Matrix.of_apply, h1, Matrix.one_apply_eq, mul_one]
              congr 1 <;> (funext a; match a with | 0 => simp [hsh])
            · have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (0 : Fin 2) hm a ≠ i) → s i = t i :=
                fun h => h1 (h 1 fun a => by rw [hsh]; decide)
              rw [ite_eq_right hnot]
              simp [Matrix.one_apply_ne h1]
          | 1 =>
            by_cases h0 : s 0 = t 0
            · have hall : ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (1 : Fin 2) hm a ≠ i) → s i = t i := by
                intro i hi; match i with
                | 0 => exact h0
                | 1 => exact absurd (hsh 0) (hi 0)
              rw [ite_eq_left hall]
              simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Matrix.of_apply, h0, Matrix.one_apply_eq, one_mul]
              congr 1 <;> (funext a; match a with | 0 => simp [hsh])
            · have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (1 : Fin 2) hm a ≠ i) → s i = t i :=
                fun h => h0 (h 0 fun a => by rw [hsh]; decide)
              rw [ite_eq_right hnot]
              simp [Matrix.one_apply_ne h0]
        rw [hY]
        exact strictPart_site M j
  | zero => exact strictPart_zero
  | add X Y _ _ hx hy => rw [strictPart_add, hx, hy, add_zero]
  | smul c X _ hx => rw [strictPart_smul, hx, smul_zero]

private theorem strictPart_bondDensity (p : Parameters) :
    strictPart (bondDensity p) = bondDensity p := by
  simp only [bondDensity, strictPart_sum, strictPart_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [strictPart_t2_traceless (generator a) (generator b) (gen_trace a) (gen_trace b)]

private theorem strictPart_eq_bondDensity (p : Parameters) {h : Bond}
    (hdens : IsBondDensity (periodic.family p) h) : strictPart h = bondDensity p := by
  let b := siteBasis (by decide : 0 < 3)
  have hdiff_mem : h - canonDens p ∈ Chain.rangeLE (Fin 3) .periodic 2 1 := by
    have hasm : assemble (d := 3) (N := 6) (k := 2) (by decide) (fun _ => h - canonDens p) ∈
        Chain.rangeLE (Fin 3) .periodic 6 1 := by
      have h6mem : 6 ∈ (periodic.family p).sizes := show 2 ≤ 6 by decide
      have eq0 : assemble (d := 3) (N := 6) (k := 2) (by decide) (fun _ => h - canonDens p) = 0 := by
        change ∑ j : Fin 6, Op.embed (Chain.shift j (by decide : 2 ≤ 6)) (h - canonDens p) = 0
        simp only [Op.embed_sub, Finset.sum_sub_distrib]
        change Chain.translationSum .periodic (by decide : 2 ≤ 6) h -
          Chain.translationSum .periodic (by decide : 2 ≤ 6) (canonDens p) = 0
        have h1 : Chain.translationSum .periodic (by decide : 2 ≤ 6) h =
            hamiltonian .periodic p 6 := hdens.2 6 h6mem (by decide)
        have h2 : Chain.translationSum .periodic (by decide : 2 ≤ 6) (canonDens p) =
            hamiltonian .periodic p 6 := (canonDens_isBondDensity p).2 6 h6mem (by decide)
        rw [h1, h2, sub_self]
      rw [eq0]
      exact Submodule.zero_mem _
    refine (mem_range_iff b (siteBasis_unit _) (h - canonDens p) 1).mpr fun w hw => ?_
    have h0 : w 0 ≠ .inl () := fun eq => hw (Or.inr ⟨1, fun i hi => by
      match i with
      | 0 => exact absurd eq hi
      | 1 => exact ⟨0, by decide, by simp [Chain.offset_zero]⟩⟩)
    have h1 : w 1 ≠ .inl () := fun eq => hw (Or.inr ⟨0, fun i hi => by
      match i with
      | 0 => exact ⟨0, by decide, by simp [Chain.offset_zero]⟩
      | 1 => exact absurd eq hi⟩)
    exact (assemble_lower_iff b (siteBasis_unit _) (by decide : 2 * 2 ≤ 6)
      (fun _ => h - canonDens p)).mp hasm 0 w h0 h1
  have hsplit : h = bondDensity p + (Op.site (potential p) 0 + (h - canonDens p)) := by
    simp [canonDens]; abel
  rw [hsplit, strictPart_add, strictPart_bondDensity, strictPart_add,
    strictPart_site, strictPart_eq_zero_of_mem_rangeLE1 hdiff_mem, add_zero, add_zero]

/-! ### Site-operator and three-site commutator identities -/

private theorem site_zero {n : ℕ} (i : Fin n) : Op.site (0 : Site) i = 0 := by
  ext s t; simp only [Op.site, Op.tensor_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem site_one {n : ℕ} (i : Fin n) : Op.site (1 : Site) i = 1 := by
  ext s t
  simp only [Op.site, Op.tensor_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hij : j = i <;> simp [hij]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hij : j = i
    · subst hij; simp [Matrix.one_apply_ne hj]
    · simp [hij, Matrix.one_apply_ne hj]

private theorem site_add {n : ℕ} (A B : Site) (i : Fin n) :
    Op.site (A + B) i = Op.site A i + Op.site B i := by
  ext s t
  simp only [Op.site, Op.tensor_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest (M : Site) :
      ∏ x ∈ Finset.univ.erase i, Function.update (fun _ : Fin n => (1 : Site)) i M x (s x) (t x) =
      ∏ x ∈ Finset.univ.erase i, (1 : Site) (s x) (t x) :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  simp only [Function.update_self, Matrix.add_apply, hrest, add_mul]

private theorem site_sub {n : ℕ} (A B : Site) (i : Fin n) :
    Op.site (A - B) i = Op.site A i - Op.site B i := by
  have h := site_add (A - B) B i
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem site_smul {n : ℕ} (c : ℂ) (A : Site) (i : Fin n) :
    Op.site (c • A) i = c • Op.site A i := by
  ext s t
  simp only [Op.site, Op.tensor_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest (M : Site) :
      ∏ x ∈ Finset.univ.erase i, Function.update (fun _ : Fin n => (1 : Site)) i M x (s x) (t x) =
      ∏ x ∈ Finset.univ.erase i, (1 : Site) (s x) (t x) :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, hrest, mul_assoc]

private theorem site_mul_same {n : ℕ} (A B : Site) (i : Fin n) :
    Op.site A i * Op.site B i = Op.site (A * B) i := by
  rw [Op.site, Op.site, Op.site, Op.tensor_mul]
  congr 1; funext j
  by_cases hij : j = i <;> simp [hij]

private theorem commute_site_of_ne {n : ℕ} (A B : Site) {i j : Fin n} (hij : i ≠ j) :
    Commute (Op.site A i) (Op.site B j) := by
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1; funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

private theorem site_eq_embed_one {N : ℕ} (A : Site) (j : Fin N) :
    Op.site A j =
      Op.embed (Chain.shift j (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)))
        (Op.site A (0 : Fin 1)) := by
  rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]

private theorem leftBond_site0 (A : Site) :
    leftBond (Op.site A (0 : Fin 2)) = Op.site A (0 : Fin 3) := by
  rw [leftBond, embed_site]; rfl

private theorem leftBond_site1 (A : Site) :
    leftBond (Op.site A (1 : Fin 2)) = Op.site A (1 : Fin 3) := by
  rw [leftBond, embed_site]; rfl

private theorem rightBond_site0 (A : Site) :
    rightBond (Op.site A (0 : Fin 2)) = Op.site A (1 : Fin 3) := by
  rw [rightBond, embed_site]; rfl

private theorem rightBond_site1 (A : Site) :
    rightBond (Op.site A (1 : Fin 2)) = Op.site A (2 : Fin 3) := by
  rw [rightBond, embed_site]; rfl

private theorem commute_leftBond_site2 (B : Bond) (A : Site) :
    Commute (leftBond B) (Op.site A (2 : Fin 3)) := by
  rw [leftBond, site_eq_embed_one A (2 : Fin 3)]
  refine commute_embed_of_disjoint _ _ (fun a c => ?_) _ _
  fin_cases a <;> fin_cases c <;> decide

private theorem commute_site0_rightBond (A : Site) (B : Bond) :
    Commute (Op.site A (0 : Fin 3)) (rightBond B) := by
  rw [rightBond, site_eq_embed_one A (0 : Fin 3)]
  refine commute_embed_of_disjoint _ _ (fun a c => ?_) _ _
  fin_cases a; fin_cases c <;> decide

private theorem lie_split_bonds (u : Bond) (X Y : Site) :
    let h₀ : Bond := u + Op.site X (0 : Fin 2) + Op.site Y (1 : Fin 2)
    ⁅leftBond h₀, rightBond h₀⁆ =
      ⁅leftBond u, rightBond u⁆ +
      leftBond ⁅u, Op.site X (1 : Fin 2)⁆ +
      rightBond ⁅Op.site Y (0 : Fin 2), u⁆ +
      leftBond (Op.site ⁅Y, X⁆ (1 : Fin 2)) := by
  intro h₀
  have hL : leftBond h₀ = leftBond u + Op.site X (0 : Fin 3) + Op.site Y (1 : Fin 3) := by
    simp only [h₀, leftBond, Op.embed_add, embed_site]; rfl
  have hR : rightBond h₀ = rightBond u + Op.site X (1 : Fin 3) + Op.site Y (2 : Fin 3) := by
    simp only [h₀, rightBond, Op.embed_add, embed_site]; rfl
  have hz1 : ⁅leftBond u, Op.site Y (2 : Fin 3)⁆ = 0 := (commute_leftBond_site2 u Y).lie_eq
  have hz2 : ⁅Op.site X (0 : Fin 3), rightBond u⁆ = 0 := (commute_site0_rightBond X u).lie_eq
  have hz3 : ⁅Op.site X (0 : Fin 3), Op.site X (1 : Fin 3)⁆ = 0 :=
    (commute_site_of_ne X X (by decide : (0 : Fin 3) ≠ 1)).lie_eq
  have hz4 : ⁅Op.site X (0 : Fin 3), Op.site Y (2 : Fin 3)⁆ = 0 :=
    (commute_site_of_ne X Y (by decide : (0 : Fin 3) ≠ 2)).lie_eq
  have hz5 : ⁅Op.site Y (1 : Fin 3), Op.site Y (2 : Fin 3)⁆ = 0 :=
    (commute_site_of_ne Y Y (by decide : (1 : Fin 3) ≠ 2)).lie_eq
  have ht1 : ⁅leftBond u, Op.site X (1 : Fin 3)⁆ = leftBond ⁅u, Op.site X (1 : Fin 2)⁆ := by
    simp only [leftBond, embed_lie, embed_site]; rfl
  have ht2 : ⁅Op.site Y (1 : Fin 3), rightBond u⁆ = rightBond ⁅Op.site Y (0 : Fin 2), u⁆ := by
    simp only [rightBond, embed_lie, embed_site]; rfl
  have ht3 : ⁅Op.site Y (1 : Fin 3), Op.site X (1 : Fin 3)⁆ =
      leftBond (Op.site ⁅Y, X⁆ (1 : Fin 2)) := by
    rw [leftBond_site1, Ring.lie_def, Ring.lie_def, site_mul_same, site_mul_same, site_sub]
  rw [hL, hR]
  simp only [add_lie, lie_add, hz1, hz2, hz3, hz4, hz5, ht1, ht2, ht3, add_zero]
  abel

private theorem translationSum_leftBond {N : ℕ} (h₂ : 2 ≤ N) (h₃ : 3 ≤ N) (B : Bond) :
    Chain.translationSum .periodic h₃ (leftBond B) = Chain.translationSum .periodic h₂ B := by
  simp only [Chain.translationSum, Boundary.starts, embed_leftBond h₂ h₃]

private theorem translationSum_rightBond {N : ℕ} (h₂ : 2 ≤ N) (h₃ : 3 ≤ N) (B : Bond) :
    Chain.translationSum .periodic h₃ (rightBond B) = Chain.translationSum .periodic h₂ B := by
  simp only [Chain.translationSum, Boundary.starts, embed_rightBond h₂ h₃, ← next_apply]
  exact Equiv.sum_comp (next N) (fun j => Op.embed (Chain.shift j h₂) B)

private theorem isHermitian_I_smul_lie {n : ℕ} {M N : Op (Fin 3) (Fin n)}
    (hM : M.IsHermitian) (hN : N.IsHermitian) : (Complex.I • ⁅M, N⁆).IsHermitian := by
  rw [Matrix.IsHermitian, Ring.lie_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq, hN.eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

private theorem isHermitian_I_smul_lie_site {M N : Site}
    (hM : M.IsHermitian) (hN : N.IsHermitian) : (Complex.I • ⁅M, N⁆).IsHermitian := by
  rw [Matrix.IsHermitian, Ring.lie_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq, hN.eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-! ### Commuting uniform single-site fields -/

private theorem commute_sum_site_embed {N : ℕ} (h₂ : 2 ≤ N) (W : Site) (h₀ : Bond)
    (hW : Commute (Op.site W (0 : Fin 2) + Op.site W 1) h₀) (j : Fin N) :
    Commute (∑ k : Fin N, Op.site W k) (Op.embed (Chain.shift j h₂) h₀) := by
  classical
  let j1 : Fin N := Chain.offset j 1
  have hne : j1 ≠ j := by
    intro eq
    have hv := congrArg Fin.val eq
    simp only [j1, Chain.offset] at hv
    have hjlt := j.isLt
    by_cases hlt : j.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hmod : (j.val + 1) % N = 0 := by rw [show j.val + 1 = N by omega, Nat.mod_self]
      rw [hmod] at hv; omega
  have hsplit : (∑ k : Fin N, Op.site W k) =
      (Op.site W j + Op.site W j1) +
      ∑ k ∈ (Finset.univ.erase j).erase j1, Op.site W k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j1⟩), add_assoc]
  rw [hsplit]
  refine Commute.add_left ?_ ?_
  · have hpair : Op.site W j + Op.site W j1 =
        Op.embed (Chain.shift j h₂) (Op.site W (0 : Fin 2) + Op.site W 1) := by
      rw [Op.embed_add, embed_site, embed_site, Chain.shift_apply, Chain.shift_apply,
        Fin.val_zero, Fin.val_one, Chain.offset_zero]
    rw [hpair, Commute, SemiconjBy, ← Op.embed_mul, ← Op.embed_mul, hW.eq]
  · refine Commute.sum_left _ _ _ fun k hk => ?_
    have hk1 : k ≠ j1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [site_eq_embed_one W k]
    refine commute_embed_of_disjoint _ _ (fun a b => ?_) _ _
    fin_cases a
    · simp only [Chain.shift_apply, Chain.offset_zero]
      fin_cases b
      · simp only [Chain.offset_zero]; exact hk0
      · exact hk1

private theorem commute_sum_site_boost {N : ℕ} (h₃ : 3 ≤ N) (W : Site) (h₀ : Bond)
    (hW : Commute (Op.site W (0 : Fin 2) + Op.site W 1) h₀) :
    Commute (∑ k : Fin N, Op.site W k)
      (Chain.translationSum .periodic h₃ ⁅leftBond h₀, rightBond h₀⁆) := by
  have h₂ : 2 ≤ N := by omega
  rw [translationSum_lie_bonds h₂ h₃]
  refine Commute.sum_right _ _ _ fun j _ => ?_
  have c1 := commute_sum_site_embed h₂ W h₀ hW j
  have c2 := commute_sum_site_embed h₂ W h₀ hW (next N j)
  rw [Ring.lie_def]
  exact (c1.mul_right c2).sub_right (c2.mul_right c1)

/-! ### Exact range three from a three-site-distinct matrix element -/

private theorem not_mem_rangeLE_two {N : ℕ} (h₆ : 6 ≤ N) (u A : Bond)
    {s0 t0 : Fin 3 → Fin 3} (hs0 : s0 0 ≠ t0 0) (hs1 : s0 1 ≠ t0 1) (hs2 : s0 2 ≠ t0 2)
    (hne : ⁅leftBond u, rightBond u⁆ s0 t0 ≠ 0) :
    charge ((by decide : 3 ≤ 6).trans h₆) u A ∉ Chain.rangeLE (Fin 3) .periodic N 2 := by
  let S : Fin N → Fin 3 := fun i => if h : i.val < 3 then s0 ⟨i.val, h⟩ else 0
  let T : Fin N → Fin 3 := fun i => if h : i.val < 3 then t0 ⟨i.val, h⟩ else 0
  have hST : ∀ a : Fin 3, S ⟨a.val, by omega⟩ ≠ T ⟨a.val, by omega⟩ := fun a => by
    have ha : a.val < 3 := a.isLt
    simp only [S, T, dite_eq_left ha]
    fin_cases a <;> assumption
  have hrange : ∀ M ∈ Chain.rangeLE (Fin 3) .periodic N 2, M S T = 0 := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem X gen =>
      rcases gen with rfl | ⟨m, hm, short, j, _, Y, rfl⟩
      · have hneST : S ≠ T := fun eq => hST 0 (congrFun eq ⟨0, by omega⟩)
        exact Matrix.one_apply_ne hneST
      · rw [Op.embed_apply]
        have hex : ¬ ∀ i : Fin N, (∀ a : Fin m, Chain.shift j hm a ≠ i) → S i = T i := by
          intro hall
          have hmem (r : Fin 3) : ∃ a : Fin m, Chain.shift j hm a = ⟨r.val, by omega⟩ := by
            by_contra hno
            push Not at hno
            exact hST r (hall ⟨r.val, by omega⟩ hno)
          obtain ⟨a0, ha0⟩ := hmem 0
          obtain ⟨a1, ha1⟩ := hmem 1
          obtain ⟨a2, ha2⟩ := hmem 2
          have h01 : a0 ≠ a1 := fun e => by
            have := ha0.symm.trans ((congrArg (Chain.shift j hm) e).trans ha1)
            have := congrArg Fin.val this; norm_num at this
          have h02 : a0 ≠ a2 := fun e => by
            have := ha0.symm.trans ((congrArg (Chain.shift j hm) e).trans ha2)
            have := congrArg Fin.val this; norm_num at this
          have h12 : a1 ≠ a2 := fun e => by
            have := ha1.symm.trans ((congrArg (Chain.shift j hm) e).trans ha2)
            have := congrArg Fin.val this; norm_num at this
          have := a0.isLt; have := a1.isLt; have := a2.isLt
          have : a0.val ≠ a1.val := fun e => h01 (Fin.ext e)
          have : a0.val ≠ a2.val := fun e => h02 (Fin.ext e)
          have : a1.val ≠ a2.val := fun e => h12 (Fin.ext e)
          omega
        exact ite_eq_right hex
    | zero => rfl
    | add X Y _ _ hx hy => simp [hx, hy]
    | smul c X _ hx => simp [hx]
  have h₃ : 3 ≤ N := (by decide : 3 ≤ 6).trans h₆
  have h₂ : 2 ≤ N := (by decide : 2 ≤ 3).trans h₃
  have hC : Chain.translationSum .periodic h₃ ⁅leftBond u, rightBond u⁆ S T =
      ⁅leftBond u, rightBond u⁆ s0 t0 := by
    simp only [Chain.translationSum, Boundary.starts, Matrix.sum_apply]
    let z0 : Fin N := ⟨0, by omega⟩
    rw [Finset.sum_eq_single z0]
    · rw [Op.embed_apply]
      have hag : ∀ i : Fin N, (∀ a : Fin 3, Chain.shift z0 h₃ a ≠ i) → S i = T i := by
        intro i hi
        have hge : ¬ i.val < 3 := by
          intro hlt
          apply hi ⟨i.val, hlt⟩
          ext; simp [z0, Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (show i.val < N by omega)]
        simp only [S, T, dite_eq_right hge]
      rw [ite_eq_left hag]
      refine congrArg₂ _ ?_ ?_
      · funext a
        have ha : (Chain.shift z0 h₃ a).val = a.val := by
          simp [z0, Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (show a.val < N by omega)]
        simp only [Function.comp_apply, S, ha, dite_eq_left a.isLt]
      · funext a
        have ha : (Chain.shift z0 h₃ a).val = a.val := by
          simp [z0, Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (show a.val < N by omega)]
        simp only [Function.comp_apply, T, ha, dite_eq_left a.isLt]
    · intro j _ hj
      rw [Op.embed_apply]
      refine ite_eq_right fun hall => ?_
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun e => hj (Fin.ext e)
      by_cases hwrap : j.val + 2 < N
      · apply hST 0
        refine hall ⟨0, by omega⟩ fun a eq => ?_
        have hv := congrArg Fin.val eq
        simp only [Chain.shift_apply, Chain.offset] at hv
        have ha := a.isLt
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · apply hST 2
        refine hall ⟨2, by omega⟩ fun a eq => ?_
        have hv := congrArg Fin.val eq
        simp only [Chain.shift_apply, Chain.offset] at hv
        have ha := a.isLt
        have hjlt := j.isLt
        by_cases hlt : j.val + a.val < N
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hsub : (j.val + a.val) % N = j.val + a.val - N := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hv; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hmem
  have hQ0 : charge h₃ u A S T = 0 := hrange _ hmem
  have hA0 : Chain.translationSum .periodic h₂ A S T = 0 :=
    hrange _ (Chain.translationSum_mem_rangeLE h₂ le_rfl A)
  simp only [charge, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hC, hA0, add_zero] at hQ0
  exact hne ((mul_eq_zero.mp hQ0).resolve_left Complex.I_ne_zero)

private theorem leftBond_apply_eq_zero_of_ne2 (B : Bond) {s0 t0 : Fin 3 → Fin 3}
    (hs2 : s0 2 ≠ t0 2) : leftBond B s0 t0 = 0 := by
  rw [leftBond_apply]; exact ite_eq_right hs2

private theorem rightBond_apply_eq_zero_of_ne0 (B : Bond) {s0 t0 : Fin 3 → Fin 3}
    (hs0 : s0 0 ≠ t0 0) : rightBond B s0 t0 = 0 := by
  rw [rightBond_apply]; exact ite_eq_right hs0

/-! ### Universal bridge from a local Reshetikhin identity plus commuting field -/

private theorem applicable_and_satisfies_of_decomp (p : Parameters) (X Y W : Site)
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hH : ∀ {N : ℕ} (h₂ : 2 ≤ N),
      hamiltonian .periodic p N =
        Chain.translationSum .periodic h₂ (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1) +
        ∑ j : Fin N, Op.site W j)
    (hW : Commute (Op.site W (0 : Fin 2) + Op.site W 1)
      (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1))
    {K : Bond}
    (hloc : LocalIdentity (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1) K)
    {s0 t0 : Fin 3 → Fin 3} (hs0 : s0 0 ≠ t0 0) (hs1 : s0 1 ≠ t0 1) (hs2 : s0 2 ≠ t0 2)
    (hwit : ⁅leftBond (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1),
      rightBond (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1)⁆ s0 t0 ≠ 0) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  let u : Bond := bondDensity p
  let h₀ : Bond := u + Op.site X (0 : Fin 2) + Op.site Y 1
  have hu_wit : ⁅leftBond u, rightBond u⁆ s0 t0 ≠ 0 := by
    have heq := congrArg (fun M : Op (Fin 3) (Fin 3) => M s0 t0) (lie_split_bonds u X Y)
    simp only [Matrix.add_apply, leftBond_apply_eq_zero_of_ne2 _ hs2,
      rightBond_apply_eq_zero_of_ne0 _ hs0, add_zero] at heq
    rwa [← heq]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hl0 : leftBond u = 0 := by rw [h0, leftBond, Op.embed_zero]
    rw [hl0, zero_lie] at hu_wit
    exact hu_wit rfl
  constructor
  · refine ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, ?_,
      canonDens p, canonDens_isBondDensity p, ?_⟩
    · intro N hN
      refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
      rw [← (canonDens_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
      exact translationInvariant_sum _ _
    · change strictPart (canonDens p) ≠ 0
      rw [strictPart_eq_bondDensity p (canonDens_isBondDensity p)]
      exact hu_ne
  · intro h hdens
    change Bond at h
    have hsp : strictPart h = u := strictPart_eq_bondDensity p hdens
    let A : Bond := Complex.I • (⁅u, Op.site X (1 : Fin 2)⁆ + ⁅Op.site Y (0 : Fin 2), u⁆ +
      Op.site ⁅Y, X⁆ (1 : Fin 2))
    have hA_herm : A.IsHermitian := by
      have h1 : (Complex.I • ⁅u, Op.site X (1 : Fin 2)⁆).IsHermitian :=
        isHermitian_I_smul_lie (bondDensity_isHermitian p) (site_herm hX 1)
      have h2 : (Complex.I • ⁅Op.site Y (0 : Fin 2), u⁆).IsHermitian :=
        isHermitian_I_smul_lie (site_herm hY 0) (bondDensity_isHermitian p)
      have h3 : (Complex.I • Op.site ⁅Y, X⁆ (1 : Fin 2)).IsHermitian := by
        rw [← site_smul]
        exact site_herm (isHermitian_I_smul_lie_site hY hX) 1
      have hA_eq : A = Complex.I • ⁅u, Op.site X (1 : Fin 2)⁆ +
          Complex.I • ⁅Op.site Y (0 : Fin 2), u⁆ +
          Complex.I • Op.site ⁅Y, X⁆ (1 : Fin 2) := by
        simp only [A, smul_add]
      rw [hA_eq]
      exact (h1.add h2).add h3
    refine ⟨A, hA_herm, 6, le_rfl, fun N _ h6 => ?_⟩
    have h₃ : 3 ≤ N := (by decide : 3 ≤ 6).trans h6
    have h₂ : 2 ≤ N := (by decide : 2 ≤ 3).trans h₃
    have h₄ : 4 ≤ N := by omega
    change charge h₃ (strictPart h) A ∈ Chain.rangeLE (Fin 3) .periodic N 3 ∧
      charge h₃ (strictPart h) A ∉ Chain.rangeLE (Fin 3) .periodic N 2 ∧
      Commute (hamiltonian .periodic p N) (charge h₃ (strictPart h) A)
    rw [hsp]
    have hQeq : charge h₃ u A =
        Complex.I • Chain.translationSum .periodic h₃ ⁅leftBond h₀, rightBond h₀⁆ := by
      have hsum : Chain.translationSum .periodic h₃ ⁅leftBond h₀, rightBond h₀⁆ =
          Chain.translationSum .periodic h₃ ⁅leftBond u, rightBond u⁆ +
          Chain.translationSum .periodic h₂ (⁅u, Op.site X (1 : Fin 2)⁆ +
            ⁅Op.site Y (0 : Fin 2), u⁆ + Op.site ⁅Y, X⁆ (1 : Fin 2)) := by
        rw [lie_split_bonds u X Y]
        simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib]
        change Chain.translationSum .periodic h₃ ⁅leftBond u, rightBond u⁆ +
            Chain.translationSum .periodic h₃ (leftBond ⁅u, Op.site X (1 : Fin 2)⁆) +
            Chain.translationSum .periodic h₃ (rightBond ⁅Op.site Y (0 : Fin 2), u⁆) +
            Chain.translationSum .periodic h₃ (leftBond (Op.site ⁅Y, X⁆ (1 : Fin 2))) = _
        rw [translationSum_leftBond h₂ h₃, translationSum_rightBond h₂ h₃,
          translationSum_leftBond h₂ h₃]
        simp only [Chain.translationSum, Boundary.starts]
        abel
      rw [hsum, smul_add]
      unfold charge A
      congr 1
      simp only [Chain.translationSum, Boundary.starts, Op.embed_smul, Finset.smul_sum]
    refine ⟨?_, not_mem_rangeLE_two h6 u A hs0 hs1 hs2 hu_wit, ?_⟩
    · rw [hQeq]
      exact Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE h₃ le_rfl _)
    · rw [hQeq, hH h₂]
      exact ((commute_translationSum_lie_bonds h₄ hloc).add_left
        (commute_sum_site_boost h₃ W h₀ hW)).smul_right Complex.I

private theorem lie_affine_bonds (B : Bond) (a c : ℂ) :
    ⁅leftBond (a • B + c • (1 : Bond)), rightBond (a • B + c • (1 : Bond))⁆ =
      a ^ 2 • ⁅leftBond B, rightBond B⁆ := by
  simp only [leftBond, rightBond, Op.embed_add, Op.embed_smul, Op.embed_one, Ring.lie_def,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

private theorem of_reshetikhin (p : Parameters)
    (hres : Lean4QIntegrability.ReshetikhinCondition.Satisfies (periodic.family p))
    {X' Y' : Site} {c : ℂ}
    {s0 t0 : Fin 3 → Fin 3} (hs0 : s0 0 ≠ t0 0) (hs1 : s0 1 ≠ t0 1) (hs2 : s0 2 ≠ t0 2)
    (hwit : ⁅leftBond (bondDensity p + Op.site X' (0 : Fin 2) + Op.site Y' 1 + c • (1 : Bond)),
      rightBond (bondDensity p + Op.site X' (0 : Fin 2) + Op.site Y' 1 + c • (1 : Bond))⁆
        s0 t0 ≠ 0) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨h₀, hdens, K, hloc⟩ := hres
  change Bond at h₀ K
  have h₀_herm : h₀.IsHermitian := hdens.1
  have h₀_sum : ∀ {N : ℕ} (h₂ : 2 ≤ N),
      Chain.translationSum .periodic h₂ h₀ = hamiltonian .periodic p N :=
    fun h₂ => hdens.2 _ h₂ h₂
  have hsp : strictPart h₀ = bondDensity p := strictPart_eq_bondDensity p hdens
  let tr₂ : Site := Matrix.of fun x y => ∑ z : Fin 3, h₀ ![x, z] ![y, z]
  let tr₁ : Site := Matrix.of fun x y => ∑ z : Fin 3, h₀ ![z, x] ![z, y]
  let X : Site := (3 : ℂ)⁻¹ • tr₂ - (h₀.trace / (3 : ℂ) ^ 2) • (1 : Site)
  let Y : Site := (3 : ℂ)⁻¹ • tr₁
  have htr₂_herm : tr₂.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, tr₂, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact congrArg (fun M : Bond => M ![x, z] ![y, z]) h₀_herm.eq
  have htr₁_herm : tr₁.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, tr₁, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact congrArg (fun M : Bond => M ![z, x] ![z, y]) h₀_herm.eq
  have htr_star : star h₀.trace = h₀.trace := by
    rw [← Matrix.trace_conjTranspose, h₀_herm.eq]
  have hX_herm : X.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, htr₂_herm.eq,
      Matrix.conjTranspose_one, star_inv₀, star_div₀, htr_star, star_pow, star_ofNat]
  have hY_herm : Y.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Y, Matrix.conjTranspose_smul, htr₁_herm.eq, star_inv₀, star_ofNat]
  have hh₀_eq : bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1 = h₀ := by
    rw [← hsp]
    simp only [strictPart, X, Y, site_sub, site_smul, site_one]
    change h₀ - (3 : ℂ)⁻¹ • Op.site tr₂ 0 - (3 : ℂ)⁻¹ • Op.site tr₁ 1 +
        (h₀.trace / (3 : ℂ) ^ 2) • 1 +
        ((3 : ℂ)⁻¹ • Op.site tr₂ 0 - (h₀.trace / (3 : ℂ) ^ 2) • 1) +
        (3 : ℂ)⁻¹ • Op.site tr₁ 1 = h₀
    module
  have hW_zero : ∀ {N : ℕ} (h₂ : 2 ≤ N),
      hamiltonian .periodic p N =
        Chain.translationSum .periodic h₂ (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1) +
        ∑ j : Fin N, Op.site (0 : Site) j := by
    intro N h₂
    rw [hh₀_eq, h₀_sum h₂]
    simp [site_zero]
  have hW_comm : Commute (Op.site (0 : Site) (0 : Fin 2) + Op.site (0 : Site) 1)
      (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1) := by
    rw [site_zero, site_zero, add_zero]; exact Commute.zero_left _
  have hu_wit : ⁅leftBond (bondDensity p), rightBond (bondDensity p)⁆ s0 t0 ≠ 0 := by
    have hdrop :
        ⁅leftBond (bondDensity p + Op.site X' (0 : Fin 2) + Op.site Y' 1 + c • (1 : Bond)),
         rightBond (bondDensity p + Op.site X' (0 : Fin 2) + Op.site Y' 1 + c • (1 : Bond))⁆ =
        ⁅leftBond (bondDensity p + Op.site X' (0 : Fin 2) + Op.site Y' 1),
         rightBond (bondDensity p + Op.site X' (0 : Fin 2) + Op.site Y' 1)⁆ := by
      have h1 := lie_affine_bonds (bondDensity p + Op.site X' (0 : Fin 2) + Op.site Y' 1) 1 c
      simpa only [one_smul, one_pow] using h1
    rw [hdrop] at hwit
    have heq := congrArg (fun M : Op (Fin 3) (Fin 3) => M s0 t0)
      (lie_split_bonds (bondDensity p) X' Y')
    simp only [Matrix.add_apply, leftBond_apply_eq_zero_of_ne2 _ hs2,
      rightBond_apply_eq_zero_of_ne0 _ hs0, add_zero] at heq
    rwa [← heq]
  have hh₀_wit : ⁅leftBond (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1),
      rightBond (bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1)⁆ s0 t0 ≠ 0 := by
    have heq := congrArg (fun M : Op (Fin 3) (Fin 3) => M s0 t0)
      (lie_split_bonds (bondDensity p) X Y)
    simp only [Matrix.add_apply, leftBond_apply_eq_zero_of_ne2 _ hs2,
      rightBond_apply_eq_zero_of_ne0 _ hs0, add_zero] at heq
    rwa [heq]
  exact applicable_and_satisfies_of_decomp p X Y 0 hX_herm hY_herm hW_zero hW_comm
    (hh₀_eq.symm ▸ hloc) hs0 hs1 hs2 hh₀_wit

/-! ### Three-site commutator matrix elements for axial and `tlQ` bonds -/

private theorem axial_comm_021_102 (w : ReshetikhinCondition.Axial.Weights) :
    ⁅leftBond w.bond, rightBond w.bond⁆ ![0, 2, 1] ![1, 0, 2] = w.q ^ 2 - w.r ^ 2 := by
  have hcol : ⁅leftBond w.bond, rightBond w.bond⁆ ![0, 2, 1] ![1, 0, 2] =
      (⁅leftBond w.bond, rightBond w.bond⁆ *ᵥ ReshetikhinCondition.Axial.ket 1 0 2) ![0, 2, 1] := by
    rw [ReshetikhinCondition.Axial.ket, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol]
  simp only [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, ReshetikhinCondition.Axial.left_act, ReshetikhinCondition.Axial.right_act, ReshetikhinCondition.Axial.Weights.act,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ReshetikhinCondition.Axial.ket_apply]
  norm_num
  ring

private theorem axial_comm_012_120 (w : ReshetikhinCondition.Axial.Weights) :
    ⁅leftBond w.bond, rightBond w.bond⁆ ![0, 1, 2] ![1, 2, 0] = w.e * w.r := by
  have hcol : ⁅leftBond w.bond, rightBond w.bond⁆ ![0, 1, 2] ![1, 2, 0] =
      (⁅leftBond w.bond, rightBond w.bond⁆ *ᵥ ReshetikhinCondition.Axial.ket 1 2 0) ![0, 1, 2] := by
    rw [ReshetikhinCondition.Axial.ket, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol]
  simp only [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, ReshetikhinCondition.Axial.left_act, ReshetikhinCondition.Axial.right_act, ReshetikhinCondition.Axial.Weights.act,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ReshetikhinCondition.Axial.ket_apply]
  norm_num

private theorem splitBond_decomp (p : Parameters) :
    splitBond p = bondDensity p + Op.site ((1 / 2 : ℂ) • potential p) (0 : Fin 2) +
      Op.site ((1 / 2 : ℂ) • potential p) 1 := by
  simp only [splitBond, smul_add, site_smul, add_assoc]

private theorem of_axial_reshetikhin (p : Parameters)
    (hres : Lean4QIntegrability.ReshetikhinCondition.Satisfies (periodic.family p))
    {t a b c d e h : ℝ} (hp : scaledAxial p t a b c d e h)
    {s0 t0 : Fin 3 → Fin 3} (hs0 : s0 0 ≠ t0 0) (hs1 : s0 1 ≠ t0 1) (hs2 : s0 2 ≠ t0 2)
    (hne : (t : ℂ) ^ 2 * ⁅leftBond (ReshetikhinCondition.Axial.weights a b c d e h).bond,
      rightBond (ReshetikhinCondition.Axial.weights a b c d e h).bond⁆ s0 t0 ≠ 0) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  refine of_reshetikhin p hres (X' := (1 / 2 : ℂ) • potential p)
    (Y' := (1 / 2 : ℂ) • potential p) (c := 0) hs0 hs1 hs2 ?_
  rw [zero_smul, add_zero, ← splitBond_decomp p, ReshetikhinCondition.Axial.standard p hp, lie_affine_bonds,
    Matrix.smul_apply, smul_eq_mul]
  exact hne

private theorem commute_diag_axial_q0 (v : Fin 3 → ℂ) (w : ReshetikhinCondition.Axial.Weights) (hq : w.q = 0) :
    Commute (Op.site (Matrix.diagonal v) (0 : Fin 2) + Op.site (Matrix.diagonal v) (1 : Fin 2)) w.bond := by
  rw [Commute, SemiconjBy]
  ext s t
  have hdiag (u : Fin 2 → Fin 3) :
      (Op.site (Matrix.diagonal v) (0 : Fin 2) + Op.site (Matrix.diagonal v) (1 : Fin 2)) u u =
        v (u 0) + v (u 1) := by
    simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  have hoff (u u' : Fin 2 → Fin 3) (hne : u ≠ u') :
      (Op.site (Matrix.diagonal v) (0 : Fin 2) + Op.site (Matrix.diagonal v) (1 : Fin 2)) u u' = 0 := by
    have h01 : u 0 ≠ u' 0 ∨ u 1 ≠ u' 1 := by
      by_contra hall; push Not at hall
      exact hne (funext fun i => by fin_cases i <;> [exact hall.1; exact hall.2])
    simp only [Matrix.add_apply, Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rcases h01 with h0 | h1
    · simp [Matrix.diagonal_apply_ne _ h0, Matrix.one_apply_ne h0]
    · simp [Matrix.diagonal_apply_ne _ h1, Matrix.one_apply_ne h1]
  rw [Matrix.mul_apply, Finset.sum_eq_single s (fun u _ hu => by rw [hoff s u hu.symm, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
      Matrix.mul_apply, Finset.sum_eq_single t (fun u _ hu => by rw [hoff u t hu, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h),
      hdiag s, hdiag t]
  simp only [ReshetikhinCondition.Axial.Weights.bond, Matrix.of_apply]
  generalize s 0 = i, s 1 = j, t 0 = k, t 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [ReshetikhinCondition.Axial.Weights.act, hq] <;> ring

private theorem onlyV5_potential (p : Parameters) (hoff : onlyV5 p) :
    potential p = (p.v 4 : ℂ) • generator 4 := by
  unfold potential
  rw [Finset.sum_eq_single (4 : Fin 8)]
  · intro i _ hi; simp [hoff i hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem generator4_eq_diagonal :
    generator 4 = Matrix.diagonal ![1, (-2 : ℂ), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [generator, Spin.sz, Spin.Level, Matrix.mul_apply, Fin.sum_univ_three]

/-! ### 1. `hyc1` (signed exchange with arbitrary uniform `v₅` field) -/

private theorem hyc1_both (p : Parameters) (hp : hyc1 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, s₁, s₂, s₃, h₀, ht, hs₁, hs₂, hs₃, hsc⟩ := hp
  let h_ref : ℝ := 2 * (s₁ - s₃) / 9
  let p_ref : Parameters := ⟨p.K, diagonalField 0 (t * h_ref)⟩
  have href : scaledAxial p_ref t (s₁ / 2) (s₂ / 2) ((s₁ + 2 * s₃) / 18) (s₂ / 2) 1 h_ref :=
    ⟨hsc.1, by simp [p_ref, diagonalField],
      fun i hi => by simp only [p_ref]; fin_cases i <;> first | rfl | contradiction⟩
  let w := ReshetikhinCondition.Axial.weights (s₁ / 2) (s₂ / 2) ((s₁ + 2 * s₃) / 18) (s₂ / 2) 1 h_ref
  have hvan : w.Vanish := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
      norm_num [w, h_ref, ReshetikhinCondition.Axial.Weights.Vanish, ReshetikhinCondition.Axial.weights,
        ReshetikhinCondition.Axial.Weights.p₁, ReshetikhinCondition.Axial.Weights.p₂, ReshetikhinCondition.Axial.Weights.p₃, ReshetikhinCondition.Axial.Weights.p₄,
        ReshetikhinCondition.Axial.Weights.p₅, ReshetikhinCondition.Axial.Weights.p₆, ReshetikhinCondition.Axial.Weights.p₇, ReshetikhinCondition.Axial.Weights.p₈, ReshetikhinCondition.Axial.Weights.p₉]
  have hloc_ref : LocalIdentity (splitBond p_ref) ((t : ℂ) ^ 3 • w.witness.bond) := by
    rw [ReshetikhinCondition.Axial.standard p_ref href]
    exact ReshetikhinCondition.lift_identity (ReshetikhinCondition.Axial.Weights.identity_of_vanish w hvan) _ _
  let X : Site := (1 / 2 : ℂ) • potential p_ref
  let W : Site := potential p - potential p_ref
  have hX_herm : X.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (pot_herm p_ref).eq]
    simp [X, one_div]
  have hbond_eq : bondDensity p + Op.site X (0 : Fin 2) + Op.site X 1 = splitBond p_ref := by
    have : bondDensity p = bondDensity p_ref := rfl
    rw [this, splitBond_decomp p_ref]
  have hH : ∀ {N : ℕ} (h₂ : 2 ≤ N),
      hamiltonian .periodic p N =
        Chain.translationSum .periodic h₂ (bondDensity p + Op.site X (0 : Fin 2) + Op.site X 1) +
        ∑ j : Fin N, Op.site W j := by
    intro N h₂
    have hpref_sum : Chain.translationSum .periodic h₂ (splitBond p_ref) =
        hamiltonian .periodic p_ref N :=
      (ReshetikhinCondition.splitBond_generates p_ref).2 N h₂ h₂
    rw [hbond_eq, hpref_sum]
    simp only [hamiltonian, dite_eq_left h₂, p_ref, W, site_sub, Finset.sum_sub_distrib]
    have : bondDensity ⟨p.K, diagonalField 0 (t * h_ref)⟩ = bondDensity p := rfl
    rw [this]
    abel
  have hW_eq : W = Matrix.diagonal (fun i : Fin 3 =>
      ((t * (h₀ - h_ref) : ℝ) : ℂ) * (![1, (-2 : ℂ), 1] i)) := by
    rw [show W = potential p - potential p_ref from rfl,
      onlyV5_potential p hsc.2.2, onlyV5_potential p_ref href.2.2, hsc.2.1, href.2.1,
      ← sub_smul, generator4_eq_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]; push_cast; ring
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
  have hW_comm : Commute (Op.site W (0 : Fin 2) + Op.site W 1)
      (bondDensity p + Op.site X (0 : Fin 2) + Op.site X 1) := by
    rw [hbond_eq, ReshetikhinCondition.Axial.standard p_ref href, hW_eq]
    refine ((commute_diag_axial_q0 _ w (by simp [w, ReshetikhinCondition.Axial.weights])).smul_right _).add_right
      ((Commute.one_right _).smul_right _)
  have hwit : ⁅leftBond (bondDensity p + Op.site X (0 : Fin 2) + Op.site X 1),
      rightBond (bondDensity p + Op.site X (0 : Fin 2) + Op.site X 1)⁆
      ![0, 1, 2] ![1, 2, 0] ≠ 0 := by
    rw [hbond_eq, ReshetikhinCondition.Axial.standard p_ref href, lie_affine_bonds, Matrix.smul_apply, smul_eq_mul,
      axial_comm_012_120]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hwer : w.e * w.r = (s₂ : ℂ) := by simp [w, ReshetikhinCondition.Axial.weights]
    rw [hwer]
    rcases hs₂ with rfl | rfl
    · simpa using pow_ne_zero 2 htC
    · simp [pow_ne_zero 2 htC]
  exact applicable_and_satisfies_of_decomp p X X W hX_herm hX_herm hH hW_comm
    (hbond_eq.symm ▸ hloc_ref) (by decide) (by decide) (by decide) hwit

public theorem periodicHYC1 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.hyc1 where
  nonempty := by
    refine ⟨⟨axialExchange (1 * (1 / 2)) (1 * (1 / 2)) (1 * ((1 + 2 * 1) / 18))
      (1 * (1 / 2)) (1 * 1), diagonalField 0 (1 * 0)⟩,
      1, 1, 1, 1, 0, one_ne_zero, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, by simp [diagonalField],
      fun i hi => by fin_cases i <;> first | rfl | contradiction⟩
  applicable p hp := (hyc1_both p hp).1
  satisfies p hp := (hyc1_both p hp).2

/-! ### 2. `hyc2` (automatically derives `pureBiquadratic`) -/

private theorem hyc2_both (p : Parameters) (hp : hyc2 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, s, ht, hs, hsc⟩ := hp
  refine of_axial_reshetikhin p (ReshetikhinCondition.periodicHyc2.satisfies p ⟨t, s, ht, hs, hsc⟩)
    hsc (s0 := ![0, 2, 1]) (t0 := ![1, 0, 2]) (by decide) (by decide) (by decide) ?_
  rw [axial_comm_021_102]
  rcases hs with rfl | rfl <;>
    (simp only [ReshetikhinCondition.Axial.weights]; norm_num; exact ht)

public theorem periodicHYC2 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.hyc2 where
  nonempty := ReshetikhinCondition.periodicHyc2.nonempty
  applicable p hp := (hyc2_both p hp).1
  satisfies p hp := (hyc2_both p hp).2

/-! ### 3. `hyc3` -/

private theorem hyc3_both (p : Parameters) (hp : hyc3 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, s, ht, hs, hsc⟩ := hp
  refine of_axial_reshetikhin p (ReshetikhinCondition.periodicHYC3.satisfies p ⟨t, s, ht, hs, hsc⟩)
    hsc (s0 := ![0, 2, 1]) (t0 := ![1, 0, 2]) (by decide) (by decide) (by decide) ?_
  rw [axial_comm_021_102]
  rcases hs with rfl | rfl <;>
    (simp only [ReshetikhinCondition.Axial.weights]; norm_num; exact ht)

public theorem periodicHYC3 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.hyc3 where
  nonempty := ReshetikhinCondition.periodicHYC3.nonempty
  applicable p hp := (hyc3_both p hp).1
  satisfies p hp := (hyc3_both p hp).2

/-! ### 4. `hyc4` -/

private theorem hyc4_both (p : Parameters) (hp : hyc4 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, s, ht, hs, hsc⟩ := hp
  refine of_axial_reshetikhin p (ReshetikhinCondition.periodicHYC4.satisfies p ⟨t, s, ht, hs, hsc⟩)
    hsc (s0 := ![0, 2, 1]) (t0 := ![1, 0, 2]) (by decide) (by decide) (by decide) ?_
  rw [axial_comm_021_102]
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφpos : 0 < φ := by unfold φ; positivity
  have hsq : ((Real.sqrt φ : ℝ) : ℂ) ^ 2 = (φ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hφpos.le]
  have hφne : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφpos.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rcases hs with rfl | rfl
  · have hsimp : (ReshetikhinCondition.Axial.weights (-(φ + 1) / 2) (1 * Real.sqrt φ / 2) ((1 + 3 * φ) / 18)
        (-1 * Real.sqrt φ / 2) 1 ((φ - 3) / (18 * φ))).q ^ 2 -
        (ReshetikhinCondition.Axial.weights (-(φ + 1) / 2) (1 * Real.sqrt φ / 2) ((1 + 3 * φ) / 18)
        (-1 * Real.sqrt φ / 2) 1 ((φ - 3) / (18 * φ))).r ^ 2 = (φ : ℂ) := by
      simp only [ReshetikhinCondition.Axial.weights]; push_cast; ring_nf; exact hsq
    rw [hsimp]
    exact mul_ne_zero (pow_ne_zero 2 htC) hφne
  · have hsimp : (ReshetikhinCondition.Axial.weights (-(φ + 1) / 2) (-1 * Real.sqrt φ / 2) ((1 + 3 * φ) / 18)
        (-(-1) * Real.sqrt φ / 2) 1 ((φ - 3) / (18 * φ))).q ^ 2 -
        (ReshetikhinCondition.Axial.weights (-(φ + 1) / 2) (-1 * Real.sqrt φ / 2) ((1 + 3 * φ) / 18)
        (-(-1) * Real.sqrt φ / 2) 1 ((φ - 3) / (18 * φ))).r ^ 2 = (φ : ℂ) := by
      simp only [ReshetikhinCondition.Axial.weights]; push_cast; ring_nf; exact hsq
    rw [hsimp]
    exact mul_ne_zero (pow_ne_zero 2 htC) hφne

public theorem periodicHYC4 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.hyc4 where
  nonempty := ReshetikhinCondition.periodicHYC4.nonempty
  applicable p hp := (hyc4_both p hp).1
  satisfies p hp := (hyc4_both p hp).2

/-! ### 5. `hyc5` -/

private theorem hyc5_both (p : Parameters) (hp : hyc5 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, s, ht, hs, hsc⟩ := hp
  refine of_axial_reshetikhin p (ReshetikhinCondition.periodicHYC5.satisfies p ⟨t, s, ht, hs, hsc⟩)
    hsc (s0 := ![0, 2, 1]) (t0 := ![1, 0, 2]) (by decide) (by decide) (by decide) ?_
  rw [axial_comm_021_102]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rcases hs with rfl | rfl
  · have hsimp : (ReshetikhinCondition.Axial.weights (-1 / 2) (-1 * Real.sqrt 2 / 4) (5 / 18)
        (1 * Real.sqrt 2 / 4) 1 (1 / 36)).q ^ 2 -
        (ReshetikhinCondition.Axial.weights (-1 / 2) (-1 * Real.sqrt 2 / 4) (5 / 18)
        (1 * Real.sqrt 2 / 4) 1 (1 / 36)).r ^ 2 = (1 / 2 : ℂ) := by
      simp only [ReshetikhinCondition.Axial.weights]; push_cast; ring_nf; rw [hsq]; norm_num
    rw [hsimp]
    exact mul_ne_zero (pow_ne_zero 2 htC) (by norm_num)
  · have hsimp : (ReshetikhinCondition.Axial.weights (-1 / 2) (-(-1) * Real.sqrt 2 / 4) (5 / 18)
        (-1 * Real.sqrt 2 / 4) 1 (1 / 36)).q ^ 2 -
        (ReshetikhinCondition.Axial.weights (-1 / 2) (-(-1) * Real.sqrt 2 / 4) (5 / 18)
        (-1 * Real.sqrt 2 / 4) 1 (1 / 36)).r ^ 2 = (1 / 2 : ℂ) := by
      simp only [ReshetikhinCondition.Axial.weights]; push_cast; ring_nf; rw [hsq]; norm_num
    rw [hsimp]
    exact mul_ne_zero (pow_ne_zero 2 htC) (by norm_num)

public theorem periodicHYC5 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.hyc5 where
  nonempty := ReshetikhinCondition.periodicHYC5.nonempty
  applicable p hp := (hyc5_both p hp).1
  satisfies p hp := (hyc5_both p hp).2

/-! ### 6. `hyc6` (automatically derives `tb`) -/

private theorem hyc6_both (p : Parameters) (hp : hyc6 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, s, x, ht, hs, hx1, hx2, hsc⟩ := hp
  refine of_axial_reshetikhin p
    (ReshetikhinCondition.periodicHYC6.satisfies p ⟨t, s, x, ht, hs, hx1, hx2, hsc⟩)
    hsc (s0 := ![0, 1, 2]) (t0 := ![1, 2, 0]) (by decide) (by decide) (by decide) ?_
  rw [axial_comm_012_120]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hval : (ReshetikhinCondition.Axial.weights ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18)
      ((s + 2 * x) / 2) 1 (4 * (1 - x ^ 2) / 9)).e *
      (ReshetikhinCondition.Axial.weights ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18)
      ((s + 2 * x) / 2) 1 (4 * (1 - x ^ 2) / 9)).r = (s : ℂ) := by
    simp only [ReshetikhinCondition.Axial.weights]; push_cast; ring
  rw [hval]
  rcases hs with rfl | rfl
  · simpa using pow_ne_zero 2 htC
  · simp [pow_ne_zero 2 htC]

public theorem periodicHYC6 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.hyc6 where
  nonempty := ReshetikhinCondition.periodicHYC6.nonempty
  applicable p hp := (hyc6_both p hp).1
  satisfies p hp := (hyc6_both p hp).2

/-! ### 7. `zf` -/

private theorem zf_both (p : Parameters) (hp : zf p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, x, ht, hsc⟩ := hp
  refine of_axial_reshetikhin p (ReshetikhinCondition.periodicZF.satisfies p ⟨t, x, ht, hsc⟩)
    hsc (s0 := ![0, 1, 2]) (t0 := ![1, 2, 0]) (by decide) (by decide) (by decide) ?_
  rw [axial_comm_012_120]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hval : (ReshetikhinCondition.Axial.weights (2 * x ^ 2 - 1 / 2) (1 / 2 + x) ((1 - 4 * x ^ 2) / 18)
      (1 / 2 - x) (-1) (4 * (x ^ 2 - 1) / 9)).e *
      (ReshetikhinCondition.Axial.weights (2 * x ^ 2 - 1 / 2) (1 / 2 + x) ((1 - 4 * x ^ 2) / 18)
      (1 / 2 - x) (-1) (4 * (x ^ 2 - 1) / 9)).r = -1 := by
    simp only [ReshetikhinCondition.Axial.weights]; push_cast; ring
  rw [hval]
  simp [pow_ne_zero 2 htC]

public theorem periodicZF :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.zf where
  nonempty := ReshetikhinCondition.periodicZF.nonempty
  applicable p hp := (zf_both p hp).1
  satisfies p hp := (zf_both p hp).2

/-! ### 8. `xxc` (automatically derives `freeMotzkin`) -/

private theorem xxc_both (p : Parameters) (hp : xxc p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨l, x, hl, hK, hv⟩ := hp
  have hsc : scaledAxial p l 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9) := by
    have eq : l * (-2 * x / 9) = -2 * l * x / 9 := by ring
    have half : l * (-1 / 2) = -l / 2 := by ring
    refine ⟨by rw [hK, axialExchange, eq, half]; simp, by rw [hv, eq]; rfl, ?_⟩
    intro i hi; rw [hv]; fin_cases i <;> first | rfl | contradiction
  refine of_axial_reshetikhin p (ReshetikhinCondition.periodicXXC.satisfies p ⟨l, x, hl, hK, hv⟩)
    hsc (s0 := ![0, 2, 1]) (t0 := ![1, 0, 2]) (by decide) (by decide) (by decide) ?_
  rw [axial_comm_021_102]
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have hval : (ReshetikhinCondition.Axial.weights 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9)).q ^ 2 -
      (ReshetikhinCondition.Axial.weights 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9)).r ^ 2 = -1 := by
    simp only [ReshetikhinCondition.Axial.weights]; norm_num
  rw [hval]
  simp [pow_ne_zero 2 hlC]

public theorem periodicXXC :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xxc where
  nonempty := ReshetikhinCondition.periodicXXC.nonempty
  applicable p hp := (xxc_both p hp).1
  satisfies p hp := (xxc_both p hp).2

/-! ### 9. `tlQ` -/

private theorem tlQ_comm_021_102 {p : Parameters} {l q : ℝ}
    (hk : p.K = orientedBlocks (-l * (q + 1 / q) / 4) (-(-l * (q + 1 / q) / 4))
      (l * (q - 1 / q) / 4) (-l * (q ^ 2 + 1 / q ^ 2) / 4) (l / 2)
      (l * (q ^ 2 - 1 / q ^ 2) / 12) (l * (q ^ 2 + 1 / q ^ 2 + 4) / 36))
    (hv : p.v = diagonalField 0 (l * (q ^ 2 + 1 / q ^ 2 - 2) / 9)) :
    ⁅leftBond (gauged p 0), rightBond (gauged p 0)⁆ ![0, 2, 1] ![1, 0, 2] =
      (l : ℂ) ^ 2 * (q : ℂ) ^ 2 := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hLR : (∑ u : Fin 3 → Fin 3,
      leftBond (gauged p 0) ![0, 2, 1] u * rightBond (gauged p 0) u ![1, 0, 2]) =
      (l : ℂ) ^ 2 * (q : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single (![1, 1, 1] : Fin 3 → Fin 3)]
    · simp only [leftBond_apply, rightBond_apply, gauged_entries hk hv, blockEntries]
      norm_num
      ring
    · intro u _ hu
      simp only [leftBond_apply, rightBond_apply, gauged_entries hk hv]
      have hu' : u 0 = 1 → u 1 = 1 → u 2 = 1 → False := fun h0 h1 h2 =>
        hu (funext fun k => by fin_cases k <;> assumption)
      generalize u 0 = a, u 1 = b, u 2 = c at hu' ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [blockEntries] at hu' ⊢
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRL : (∑ u : Fin 3 → Fin 3,
      rightBond (gauged p 0) ![0, 2, 1] u * leftBond (gauged p 0) u ![1, 0, 2]) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [leftBond_apply, rightBond_apply, gauged_entries hk hv]
    generalize u 0 = a, u 1 = b, u 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [blockEntries]
  rw [hLR, hRL, sub_zero]

private theorem tlQ_both (p : Parameters) (hp : tlQ p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨l, q, hl, hq, hk, hv⟩ := hp
  have hres := ReshetikhinCondition.periodicTlQ.satisfies p ⟨l, q, hl, hq, hk, hv⟩
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have hg_decomp : gauged p 0 =
      bondDensity p +
      Op.site ((1 / 2 : ℂ) • potential p) (0 : Fin 2) +
      Op.site ((1 / 2 : ℂ) • potential p) 1 := by
    simp only [gauged, zero_smul, add_zero, smul_add, site_smul, add_assoc]
  refine of_reshetikhin p hres
    (X' := (1 / 2 : ℂ) • potential p)
    (Y' := (1 / 2 : ℂ) • potential p)
    (c := 0) (s0 := ![0, 2, 1]) (t0 := ![1, 0, 2]) (by decide) (by decide) (by decide) ?_
  rw [zero_smul, add_zero, ← hg_decomp, tlQ_comm_021_102 hk hv]
  exact mul_ne_zero (pow_ne_zero 2 hlC) (pow_ne_zero 2 hqC)

public theorem periodicTlQ :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.tlQ where
  nonempty := ReshetikhinCondition.periodicTlQ.nonempty
  applicable p hp := (tlQ_both p hp).1
  satisfies p hp := (tlQ_both p hp).2

/-! ### 10. `kmz4` (zero-`x` XXC exchange with arbitrary uniform `v₅` field) -/

private theorem kmz4_both (p : Parameters) (hp : kmz4 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨x, hK, hv⟩ := hp
  let p₀ : Parameters := ⟨p.K, 0⟩
  have hsc : scaledAxial p₀ 1 0 (-1 / 2) 0 (-1 / 2) 0 0 := by
    refine ⟨?_, by simp [p₀], fun _ _ => rfl⟩
    rw [show p₀.K = p.K from rfl, hK, axialExchange]; simp
  let w := ReshetikhinCondition.Axial.weights 0 (-1 / 2) 0 (-1 / 2) 0 0
  have hvan : w.Vanish := by
    norm_num [w, ReshetikhinCondition.Axial.Weights.Vanish, ReshetikhinCondition.Axial.weights,
      ReshetikhinCondition.Axial.Weights.p₁, ReshetikhinCondition.Axial.Weights.p₂, ReshetikhinCondition.Axial.Weights.p₃, ReshetikhinCondition.Axial.Weights.p₄,
      ReshetikhinCondition.Axial.Weights.p₅, ReshetikhinCondition.Axial.Weights.p₆, ReshetikhinCondition.Axial.Weights.p₇, ReshetikhinCondition.Axial.Weights.p₈, ReshetikhinCondition.Axial.Weights.p₉]
  have hbond_eq : bondDensity p = w.bond := by
    have h1 : splitBond p₀ = bondDensity p := by
      have hpot0 : potential p₀ = 0 := by simp [potential, p₀]
      have hbd : bondDensity p₀ = bondDensity p := rfl
      rw [splitBond, hpot0, site_zero, site_zero, add_zero, smul_zero, add_zero, hbd]
    rw [← h1, ReshetikhinCondition.Axial.standard p₀ hsc]
    norm_num [w]
  have hloc : LocalIdentity (bondDensity p + Op.site (0 : Site) (0 : Fin 2) + Op.site (0 : Site) 1)
      w.witness.bond := by
    rw [site_zero, site_zero, add_zero, add_zero, hbond_eq]
    exact ReshetikhinCondition.Axial.Weights.identity_of_vanish w hvan
  have hH : ∀ {N : ℕ} (h₂ : 2 ≤ N),
      hamiltonian .periodic p N =
        Chain.translationSum .periodic h₂
          (bondDensity p + Op.site (0 : Site) (0 : Fin 2) + Op.site (0 : Site) 1) +
        ∑ j : Fin N, Op.site (potential p) j := by
    intro N h₂
    simp only [hamiltonian, dite_eq_left h₂, site_zero, add_zero]
  have hW_eq : potential p = Matrix.diagonal (fun i : Fin 3 =>
      ((-2 * x / 3 : ℝ) : ℂ) * (![1, (-2 : ℂ), 1] i)) := by
    have hoff : onlyV5 p := fun i hi => by rw [hv]; fin_cases i <;> first | rfl | contradiction
    rw [onlyV5_potential p hoff, hv, generator4_eq_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [diagonalField, Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]
  have hW_comm : Commute (Op.site (potential p) (0 : Fin 2) + Op.site (potential p) 1)
      (bondDensity p + Op.site (0 : Site) (0 : Fin 2) + Op.site (0 : Site) 1) := by
    rw [site_zero, site_zero, add_zero, add_zero, hbond_eq, hW_eq]
    exact commute_diag_axial_q0 _ w (by norm_num [w, ReshetikhinCondition.Axial.weights])
  have hwit : ⁅leftBond (bondDensity p + Op.site (0 : Site) (0 : Fin 2) + Op.site (0 : Site) 1),
      rightBond (bondDensity p + Op.site (0 : Site) (0 : Fin 2) + Op.site (0 : Site) 1)⁆
      ![0, 2, 1] ![1, 0, 2] ≠ 0 := by
    rw [site_zero, site_zero, add_zero, add_zero, hbond_eq, axial_comm_021_102]
    norm_num [w, ReshetikhinCondition.Axial.weights]
  exact applicable_and_satisfies_of_decomp p 0 0 (potential p)
    Matrix.isHermitian_zero Matrix.isHermitian_zero hH hW_comm hloc
    (by decide) (by decide) (by decide) hwit

public theorem periodicKMZ4 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.kmz4 where
  nonempty := ⟨⟨Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, 0, 0, -1 / 2, -1 / 2],
    diagonalField 0 0⟩, 0, rfl, by simp [diagonalField]⟩
  applicable p hp := (kmz4_both p hp).1
  satisfies p hp := (kmz4_both p hp).2

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
