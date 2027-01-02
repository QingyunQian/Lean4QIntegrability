module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Entries
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Periodic
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.SplitBond
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodic `GeneralizedReshetikhinCondition` proofs on three additional integrable
subdomains of `SpinOneNearestNeighbor`: `perkSchultz`, `fkm1`, and `izerginKorepin`.

Each family admits a Hermitian generating bond density `h₀` satisfying the local
Reshetikhin identity `LocalIdentity h₀ K`. Decomposing `h₀ = bondDensity p + X ⊗ I + I ⊗ Y`
rewrites the boost charge `Q_N = i ∑_j [h₀,j, h₀,j+1]` as `charge h₃ (bondDensity p) A`
for an explicit Hermitian two-site correction `A`. Evaluating the three-site-distinct
matrix element `⟨+0-| [h₀,12, h₀,23] |0-+⟩` proves exact range three for every `N ≥ 6`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open Lean4QIntegrability.HokkyoNonintegrability (translationInvariant_sum)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond
  leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (commute_embed_of_disjoint commute_translationSum_lie_bonds embed_leftBond embed_lie
   embed_rightBond next next_apply)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (blockEntries gauged gauged_entries splitBond splitBond_generates lift_identity split_entry)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
  (ket ket_apply all_three)
open scoped Matrix

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

private abbrev Site := Spin.Mat 2
private abbrev Bond := Op (Fin 3) (Fin 2)

private theorem pair_eq_iff (x y : Fin 2 → Fin 3) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption

/-! ### Strict two-site part and boost-charge bridge from `ReshetikhinCondition.Satisfies` -/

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
      · subst hxy; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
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
      · subst hxy; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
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

private theorem leftBond_site1 (A : Site) :
    leftBond (Op.site A (1 : Fin 2)) = Op.site A (1 : Fin 3) := by
  rw [leftBond, embed_site]; rfl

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
  let u : Bond := bondDensity p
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
  have hh₀_eq : u + Op.site X (0 : Fin 2) + Op.site Y 1 = h₀ := by
    change bondDensity p + Op.site X (0 : Fin 2) + Op.site Y 1 = h₀
    rw [← hsp]
    simp only [strictPart, X, Y, site_sub, site_smul, site_one]
    change h₀ - (3 : ℂ)⁻¹ • Op.site tr₂ 0 - (3 : ℂ)⁻¹ • Op.site tr₁ 1 +
        (h₀.trace / (3 : ℂ) ^ 2) • 1 +
        ((3 : ℂ)⁻¹ • Op.site tr₂ 0 - (h₀.trace / (3 : ℂ) ^ 2) • 1) +
        (3 : ℂ)⁻¹ • Op.site tr₁ 1 = h₀
    module
  have hu_wit : ⁅leftBond u, rightBond u⁆ s0 t0 ≠ 0 := by
    have hdrop :
        ⁅leftBond (u + Op.site X' (0 : Fin 2) + Op.site Y' 1 + c • (1 : Bond)),
         rightBond (u + Op.site X' (0 : Fin 2) + Op.site Y' 1 + c • (1 : Bond))⁆ =
        ⁅leftBond (u + Op.site X' (0 : Fin 2) + Op.site Y' 1),
         rightBond (u + Op.site X' (0 : Fin 2) + Op.site Y' 1)⁆ := by
      have h1 := lie_affine_bonds (u + Op.site X' (0 : Fin 2) + Op.site Y' 1) 1 c
      simpa only [one_smul, one_pow] using h1
    rw [hdrop] at hwit
    have heq := congrArg (fun M : Op (Fin 3) (Fin 3) => M s0 t0) (lie_split_bonds u X' Y')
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
  · intro h hdens'
    change Bond at h
    have hsp' : strictPart h = u := strictPart_eq_bondDensity p hdens'
    let A : Bond := Complex.I • (⁅u, Op.site X (1 : Fin 2)⁆ + ⁅Op.site Y (0 : Fin 2), u⁆ +
      Op.site ⁅Y, X⁆ (1 : Fin 2))
    have hA_herm : A.IsHermitian := by
      have h1 : (Complex.I • ⁅u, Op.site X (1 : Fin 2)⁆).IsHermitian :=
        isHermitian_I_smul_lie (bondDensity_isHermitian p) (site_herm hX_herm 1)
      have h2 : (Complex.I • ⁅Op.site Y (0 : Fin 2), u⁆).IsHermitian :=
        isHermitian_I_smul_lie (site_herm hY_herm 0) (bondDensity_isHermitian p)
      have h3 : (Complex.I • Op.site ⁅Y, X⁆ (1 : Fin 2)).IsHermitian := by
        rw [← site_smul]
        exact site_herm (isHermitian_I_smul_lie_site hY_herm hX_herm) 1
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
    rw [hsp']
    have hQeq : charge h₃ u A =
        Complex.I • Chain.translationSum .periodic h₃ ⁅leftBond h₀, rightBond h₀⁆ := by
      have hsum : Chain.translationSum .periodic h₃ ⁅leftBond h₀, rightBond h₀⁆ =
          Chain.translationSum .periodic h₃ ⁅leftBond u, rightBond u⁆ +
          Chain.translationSum .periodic h₂ (⁅u, Op.site X (1 : Fin 2)⁆ +
            ⁅Op.site Y (0 : Fin 2), u⁆ + Op.site ⁅Y, X⁆ (1 : Fin 2)) := by
        rw [← hh₀_eq, lie_split_bonds u X Y]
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
    · rw [hQeq, ← h₀_sum h₂]
      exact (commute_translationSum_lie_bonds h₄ hloc).smul_right Complex.I

private theorem gauged_isBondDensity (p : Parameters) (g : ℝ) :
    IsBondDensity (periodic.family p) (gauged p g) := by
  constructor
  · have hz : (Spin.sz 2).IsHermitian := generator_isHermitian 2
    change (gauged p g).IsHermitian
    simp only [Matrix.IsHermitian, gauged, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, (bondDensity_isHermitian p).eq, (site_herm (pot_herm p) _).eq,
      (site_herm hz _).eq, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  · intro N _ hN
    change Chain.translationSum .periodic hN (gauged p g) = hamiltonian .periodic p N
    have right (V : Site) :
        ∑ j : Fin N, Op.site V (Chain.shift j hN (1 : Fin 2)) =
          ∑ j : Fin N, Op.site V j :=
      Equiv.sum_comp (next N) (fun j => Op.site V j)
    have left (V : Site) (j : Fin N) :
        Op.site V (Chain.shift j hN (0 : Fin 2)) = Op.site V j := by
      rw [Chain.shift_apply, Fin.val_zero, Chain.offset_zero]
    simp only [hamiltonian, dite_eq_left hN, gauged, Chain.translationSum, Boundary.starts,
      Op.embed_add, Op.embed_sub, Op.embed_smul, embed_site, left,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, right,
      sub_self, smul_zero, add_zero]
    rw [← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem gauged_decomp (p : Parameters) (g : ℂ) :
    gauged p g = bondDensity p +
      Op.site ((1 / 2 : ℂ) • potential p + g • Spin.sz 2) (0 : Fin 2) +
      Op.site ((1 / 2 : ℂ) • potential p - g • Spin.sz 2) 1 := by
  simp only [gauged, site_add, site_sub, site_smul, smul_add, smul_sub]
  abel

private theorem splitBond_decomp (p : Parameters) :
    splitBond p = bondDensity p +
      Op.site ((1 / 2 : ℂ) • potential p) (0 : Fin 2) +
      Op.site ((1 / 2 : ℂ) • potential p) 1 := by
  simp only [splitBond, smul_add, site_smul, add_assoc]

/-! ### 1. `perkSchultz` -/

private theorem zero_field : diagonalField 0 0 = 0 := by
  funext i; fin_cases i <;> rfl

private theorem perkSchultz_comm_012_120 {p : Parameters} {l q : ℝ}
    (hk : p.K = orientedBlocks (-l / 2) (-l / 2) 0 (-l * (q + 1 / q) / 4) (-l / 2)
      (l * (1 / q - q) / 12) (-l * (q + 1 / q) / 12))
    (hv : p.v = 0) :
    ⁅leftBond (gauged p 0), rightBond (gauged p 0)⁆ ![0, 1, 2] ![1, 2, 0] = (l : ℂ) ^ 2 := by
  have hv' : p.v = diagonalField 0 0 := hv.trans zero_field.symm
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hLR : (∑ u : Fin 3 → Fin 3,
      leftBond (gauged p 0) ![0, 1, 2] u * rightBond (gauged p 0) u ![1, 2, 0]) =
      (l : ℂ) ^ 2 := by
    rw [Finset.sum_eq_single (![1, 0, 2] : Fin 3 → Fin 3)]
    · simp only [leftBond_apply, rightBond_apply, gauged_entries hk hv', blockEntries]
      norm_num; ring
    · intro u _ hu
      simp only [leftBond_apply, rightBond_apply, gauged_entries hk hv']
      have hu' : u 0 = 1 → u 1 = 0 → u 2 = 2 → False := fun h0 h1 h2 =>
        hu (funext fun k => by fin_cases k <;> assumption)
      generalize u 0 = a, u 1 = b, u 2 = c at hu' ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [blockEntries] at hu' ⊢
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRL : (∑ u : Fin 3 → Fin 3,
      rightBond (gauged p 0) ![0, 1, 2] u * leftBond (gauged p 0) u ![1, 2, 0]) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [leftBond_apply, rightBond_apply, gauged_entries hk hv']
    generalize u 0 = a, u 1 = b, u 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [blockEntries]
  rw [hLR, hRL, sub_zero]

private theorem perkSchultz_both (p : Parameters) (hp : perkSchultz p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨l, q, hlq, hk, hv⟩ := hp
  have hres := ReshetikhinCondition.periodicPerkSchultz.satisfies p ⟨l, q, hlq, hk, hv⟩
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hlq)
  refine of_reshetikhin p hres
    (X' := (1 / 2 : ℂ) • potential p + (0 : ℂ) • Spin.sz 2)
    (Y' := (1 / 2 : ℂ) • potential p - (0 : ℂ) • Spin.sz 2)
    (c := 0) (s0 := ![0, 1, 2]) (t0 := ![1, 2, 0]) (by decide) (by decide) (by decide) ?_
  rw [← gauged_decomp p 0, zero_smul, add_zero, perkSchultz_comm_012_120 hk hv]
  exact pow_ne_zero 2 hlC

public theorem periodicPerkSchultz :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.perkSchultz where
  nonempty := ReshetikhinCondition.periodicPerkSchultz.nonempty
  applicable p hp := (perkSchultz_both p hp).1
  satisfies p hp := (perkSchultz_both p hp).2

/-! ### 2. `fkm1` -/

private def fkmAct (t : ℂ) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => -(t ^ 2 + 2) • v 0 0
  | 0, 1 => (3 * t) • v 1 0
  | 0, 2 => (t ^ 2 - 1) • v 0 2 + (3 * t) • v 2 0
  | 1, 0 => (3 * t) • v 0 1 + (t ^ 2 - 1) • v 1 0
  | 1, 1 => (2 * t ^ 2 + 1) • v 1 1
  | 1, 2 => (3 * t) • v 2 1
  | 2, 0 => (3 * t) • v 0 2
  | 2, 1 => (3 * t) • v 1 2 + (t ^ 2 - 1) • v 2 1
  | 2, 2 => (2 * t ^ 2 + 1) • v 2 2

private def fkmWAct (t : ℂ) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => (-18 * t ^ 2 * (t ^ 2 + 2)) • v 0 0
  | 0, 1 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 1 0
  | 0, 2 => (18 * t ^ 2 * (t ^ 2 - 1)) • v 0 2 + (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 2 0
  | 1, 0 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 0 1 + (18 * t ^ 2 * (t ^ 2 - 1)) • v 1 0
  | 1, 1 => (18 * t ^ 2 * (2 * t ^ 2 + 1)) • v 1 1
  | 1, 2 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 2 1
  | 2, 0 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 0 2
  | 2, 1 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 1 2 + (18 * t ^ 2 * (t ^ 2 - 1)) • v 2 1
  | 2, 2 => (18 * t ^ 2 * (2 * t ^ 2 + 1)) • v 2 2

private def fkmBond (t : ℂ) : Bond :=
  Matrix.of fun s u => fkmAct t (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (u 0) (u 1)

private def fkmWitness (t : ℂ) : Bond :=
  Matrix.of fun s u => fkmWAct t (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (u 0) (u 1)

private theorem fkm_left (t : ℂ) (i j k : Fin 3) :
    leftBond (fkmBond t) *ᵥ ket i j k = fkmAct t (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [fkmBond, fkmAct, ket_apply, h]

private theorem fkm_right (t : ℂ) (i j k : Fin 3) :
    rightBond (fkmBond t) *ᵥ ket i j k = fkmAct t (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [fkmBond, fkmAct, ket_apply, h]

private theorem fkmW_left (t : ℂ) (i j k : Fin 3) :
    leftBond (fkmWitness t) *ᵥ ket i j k = fkmWAct t (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [fkmWitness, fkmWAct, ket_apply, h]

private theorem fkmW_right (t : ℂ) (i j k : Fin 3) :
    rightBond (fkmWitness t) *ᵥ ket i j k = fkmWAct t (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [fkmWitness, fkmWAct, ket_apply, h]

set_option maxHeartbeats 800000 in
-- Expand 27 sparse three-site columns of the FKM1 double commutator.
private theorem fkm_columns (t : ℂ) (i j k : Fin 3) :
    (⁅leftBond (fkmBond t) + rightBond (fkmBond t),
        ⁅leftBond (fkmBond t), rightBond (fkmBond t)⁆⁆ -
      (rightBond (fkmWitness t) - leftBond (fkmWitness t))) *ᵥ ket i j k = 0 := by
  revert i j k
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      fkm_left, fkm_right, fkmW_left, fkmW_right, fkmAct, fkmWAct] <;>
    module

private theorem fkm_localIdentity (t : ℂ) : LocalIdentity (fkmBond t) (fkmWitness t) := by
  apply sub_eq_zero.mp
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  simpa only [ket, hs, Matrix.zero_mulVec] using fkm_columns t (s 0) (s 1) (s 2)

private theorem fkm_comm_012_120 (t : ℂ) :
    ⁅leftBond (fkmBond t), rightBond (fkmBond t)⁆ ![0, 1, 2] ![1, 2, 0] = 9 * t ^ 2 := by
  have hcol : ⁅leftBond (fkmBond t), rightBond (fkmBond t)⁆ ![0, 1, 2] ![1, 2, 0] =
      (⁅leftBond (fkmBond t), rightBond (fkmBond t)⁆ *ᵥ ket 1 2 0) ![0, 1, 2] := by
    rw [ket, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol]
  simp only [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul, fkm_left, fkm_right, fkmAct,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  norm_num; ring

set_option maxHeartbeats 1200000 in
-- Reduce the 81 entries of splitBond for FKM1 against the polynomial form.
private theorem fkm_split_eq {p : Parameters} {t : ℝ} (ht : t ≠ 0)
    (hK : p.K = realBlocks (1 / 2) (1 / 2) 0 0 0 (1 / 2) (-1 / (6 * t)) (-t / 6) ((t + 1 / t) / 18))
    (hv : p.v = diagonalField (-(t + 1 / t) / 3) (-(t + 1 / t) / 9)) :
    splitBond p = (1 / (3 * (t : ℂ))) • fkmBond (t : ℂ) +
      (-(2 * (t : ℂ) ^ 2 - 1) / (9 * (t : ℂ))) • (1 : Bond) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s u
  rw [split_entry, hK, hv, bondCoeff_rows, spinEntry_table]
  simp only [fkmBond, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, pair_eq_iff]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, realBlocks, diagonalField] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [fkmAct] <;>
    ring_nf <;>
    norm_num [sq, Complex.I_sq] <;>
    field_simp [htC]

private theorem fkm1_both (p : Parameters) (hp : fkm1 p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hsp_eq := fkm_split_eq ht hK hv
  have hres : Lean4QIntegrability.ReshetikhinCondition.Satisfies (periodic.family p) := by
    refine ⟨splitBond p, splitBond_generates p, (1 / (3 * (t : ℂ))) ^ 3 • fkmWitness (t : ℂ), ?_⟩
    rw [hsp_eq]
    exact lift_identity (fkm_localIdentity (t : ℂ)) _ _
  refine of_reshetikhin p hres
    (X' := (1 / 2 : ℂ) • potential p)
    (Y' := (1 / 2 : ℂ) • potential p)
    (c := 0) (s0 := ![0, 1, 2]) (t0 := ![1, 2, 0]) (by decide) (by decide) (by decide) ?_
  rw [zero_smul, add_zero, ← splitBond_decomp p, hsp_eq, lie_affine_bonds,
    Matrix.smul_apply, smul_eq_mul, fkm_comm_012_120]
  have hval : (1 / (3 * (t : ℂ))) ^ 2 * (9 * (t : ℂ) ^ 2) = 1 := by field_simp [htC]; ring
  rw [hval]
  exact one_ne_zero

public theorem periodicFKM1 :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.fkm1 where
  nonempty := ⟨⟨realBlocks (1 / 2) (1 / 2) 0 0 0 (1 / 2) (-1 / (6 * 1)) (-1 / 6) ((1 + 1 / 1) / 18),
    diagonalField (-(1 + 1 / 1) / 3) (-(1 + 1 / 1) / 9)⟩, 1, one_ne_zero, rfl, rfl⟩
  applicable p hp := (fkm1_both p hp).1
  satisfies p hp := (fkm1_both p hp).2

/-! ### 3. `izerginKorepin` via abstract eight-weight sparse columns -/

private structure IKWeights where
  a : ℂ
  b₀ : ℂ
  b₂ : ℂ
  d : ℂ
  r : ℂ
  q₀ : ℂ
  q₂ : ℂ
  e : ℂ

namespace IKWeights

private def act (w : IKWeights) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => w.a • v 0 0
  | 0, 1 => w.r • v 1 0
  | 0, 2 => w.b₀ • v 0 2 + w.q₀ • v 1 1 + w.e • v 2 0
  | 1, 0 => w.r • v 0 1
  | 1, 1 => w.q₀ • v 0 2 + w.d • v 1 1 + w.q₂ • v 2 0
  | 1, 2 => w.r • v 2 1
  | 2, 0 => w.e • v 0 2 + w.q₂ • v 1 1 + w.b₂ • v 2 0
  | 2, 1 => w.r • v 1 2
  | 2, 2 => w.a • v 2 2

private def bond (w : IKWeights) : Bond :=
  Matrix.of fun s x => w.act (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (x 0) (x 1)

private def witness (w : IKWeights) : IKWeights :=
  ⟨2 * w.a * w.r ^ 2,
   2 * (w.b₀ * w.r ^ 2 + w.d * w.q₀ ^ 2),
   2 * (w.b₂ * w.r ^ 2 + w.d * w.q₂ ^ 2),
   2 * (w.a * w.q₀ ^ 2 + w.b₀ * w.q₂ ^ 2 + w.d * w.r ^ 2),
   w.r * (w.a ^ 2 + w.r ^ 2),
   w.a ^ 2 * w.q₀ + w.a * w.b₀ * w.q₀ - w.a * w.d * w.q₀ - w.a * w.e * w.q₂ +
     2 * w.b₀ * w.e * w.q₂ + w.q₀ * w.r ^ 2,
   w.a ^ 2 * w.q₂ + w.a * w.b₂ * w.q₂ - w.a * w.d * w.q₂ - w.a * w.e * w.q₀ +
     2 * w.b₂ * w.e * w.q₀ + w.q₂ * w.r ^ 2,
   2 * (w.d * w.q₀ * w.q₂ + w.e * w.r ^ 2)⟩

private def p1 (w : IKWeights) : ℂ := -2*w.a*w.e^2 - 2*w.a*w.q₀^2 + 2*w.a*w.r^2 + 2*w.b₀*w.e^2 - 2*w.b₀*w.r^2 - 2*w.d*w.q₀^2
private def p2 (w : IKWeights) : ℂ := w.a^2*w.e - w.a*w.b₀*w.e - w.a*w.b₂*w.e - w.a*w.q₀*w.q₂ + w.b₀*w.b₂*w.e - w.b₀*w.q₀*w.q₂ - 2*w.d*w.q₀*w.q₂ + w.e^3 + w.e*w.q₀^2 - 2*w.e*w.r^2
private def p3 (w : IKWeights) : ℂ := -2*w.a*w.q₀*w.r - w.b₀*w.q₀*w.r - w.d*w.q₀*w.r + 2*w.e*w.q₀*w.r - w.e*w.q₂*w.r
private def p4 (w : IKWeights) : ℂ := -2*w.a*w.e*w.q₀ - w.b₂*w.e*w.q₀ + w.d*w.e*w.q₀ + w.e^2*w.q₂ - w.q₀^2*w.q₂ + 2*w.q₀*w.r^2
private def p5 (w : IKWeights) : ℂ := -w.a^2*w.q₂ - w.a*w.b₂*w.q₂ + w.a*w.d*w.q₂ + 3*w.a*w.e*w.q₀ + w.b₀^2*w.q₂ + w.b₀*w.b₂*w.q₂ - w.b₀*w.d*w.q₂ - w.b₀*w.e*w.q₀ - 2*w.b₂*w.e*w.q₀ + w.e^2*w.q₂ + w.q₀^2*w.q₂ - 2*w.q₀*w.r^2
private def p6 (w : IKWeights) : ℂ := w.a^2*w.r - w.d^2*w.r - w.q₀^2*w.r + 2*w.q₀*w.q₂*w.r - w.q₂^2*w.r
private def p7 (w : IKWeights) : ℂ := w.b₀*w.q₀*w.q₂ - w.b₂*w.q₀*w.q₂ - w.e*w.q₀^2 + w.e*w.q₂^2
private def p8 (w : IKWeights) : ℂ := 2*w.a*w.e*w.q₂ + w.b₀*w.e*w.q₂ - w.d*w.e*w.q₂ - w.e^2*w.q₀ + w.q₀*w.q₂^2 - 2*w.q₂*w.r^2
private def p9 (w : IKWeights) : ℂ := -w.a^2*w.r + w.b₀^2*w.r + w.e^2*w.r - w.q₀^2*w.r
private def p10 (w : IKWeights) : ℂ := -w.b₀*w.e*w.r - w.b₂*w.e*w.r + w.q₀*w.q₂*w.r
private def p11 (w : IKWeights) : ℂ := -2*w.b₀*w.e^2 - 2*w.b₀*w.q₂^2 + 2*w.b₀*w.r^2 + 2*w.b₂*w.e^2 + 2*w.b₂*w.q₀^2 - 2*w.b₂*w.r^2 + 2*w.d*w.q₀^2 - 2*w.d*w.q₂^2
private def p12 (w : IKWeights) : ℂ := w.b₀*w.q₀*w.r - 2*w.b₀*w.q₂*w.r + 2*w.b₂*w.q₀*w.r - w.b₂*w.q₂*w.r + w.d*w.q₀*w.r - w.d*w.q₂*w.r - w.e*w.q₀*w.r + w.e*w.q₂*w.r
private def p13 (w : IKWeights) : ℂ := w.a^2*w.q₀ + w.a*w.b₀*w.q₀ - w.a*w.d*w.q₀ - 3*w.a*w.e*w.q₂ - w.b₀*w.b₂*w.q₀ + 2*w.b₀*w.e*w.q₂ - w.b₂^2*w.q₀ + w.b₂*w.d*w.q₀ + w.b₂*w.e*w.q₂ - w.e^2*w.q₀ - w.q₀*w.q₂^2 + 2*w.q₂*w.r^2
private def p14 (w : IKWeights) : ℂ := -w.a^2*w.e + w.a*w.b₀*w.e + w.a*w.b₂*w.e + w.a*w.q₀*w.q₂ - w.b₀*w.b₂*w.e + w.b₂*w.q₀*w.q₂ + 2*w.d*w.q₀*w.q₂ - w.e^3 - w.e*w.q₂^2 + 2*w.e*w.r^2
private def p15 (w : IKWeights) : ℂ := w.a^2*w.q₀ + w.a*w.b₀*w.q₀ - w.a*w.d*w.q₀ - w.a*w.e*w.q₂ + w.b₀*w.d*w.q₀ + 2*w.b₀*w.e*w.q₂ - 2*w.d^2*w.q₀ + w.d*w.e*w.q₂ - w.q₀^3 - w.q₀*w.q₂^2 + 2*w.q₀*w.r^2
private def p16 (w : IKWeights) : ℂ := 2*w.a*w.q₂*w.r + w.b₂*w.q₂*w.r + w.d*w.q₂*w.r + w.e*w.q₀*w.r - 2*w.e*w.q₂*w.r
private def p17 (w : IKWeights) : ℂ := 2*w.a*w.q₀^2 - 2*w.a*w.q₂^2 + 2*w.b₀*w.q₂^2 - 2*w.b₂*w.q₀^2
private def p18 (w : IKWeights) : ℂ := -w.a^2*w.q₂ - w.a*w.b₂*w.q₂ + w.a*w.d*w.q₂ + w.a*w.e*w.q₀ - w.b₂*w.d*w.q₂ - 2*w.b₂*w.e*w.q₀ + 2*w.d^2*w.q₂ - w.d*w.e*w.q₀ + w.q₀^2*w.q₂ + w.q₂^3 - 2*w.q₂*w.r^2
private def p19 (w : IKWeights) : ℂ := w.a^2*w.r - w.b₂^2*w.r - w.e^2*w.r + w.q₂^2*w.r
private def p20 (w : IKWeights) : ℂ := 2*w.a*w.e^2 + 2*w.a*w.q₂^2 - 2*w.a*w.r^2 - 2*w.b₂*w.e^2 + 2*w.b₂*w.r^2 + 2*w.d*w.q₂^2

private def Vanish (w : IKWeights) : Prop :=
  w.p1 = 0 ∧ w.p2 = 0 ∧ w.p3 = 0 ∧ w.p4 = 0 ∧ w.p5 = 0 ∧
  w.p6 = 0 ∧ w.p7 = 0 ∧ w.p8 = 0 ∧ w.p9 = 0 ∧ w.p10 = 0 ∧
  w.p11 = 0 ∧ w.p12 = 0 ∧ w.p13 = 0 ∧ w.p14 = 0 ∧ w.p15 = 0 ∧
  w.p16 = 0 ∧ w.p17 = 0 ∧ w.p18 = 0 ∧ w.p19 = 0 ∧ w.p20 = 0

private def residual (w : IKWeights) : Op (Fin 3) (Fin 3) :=
  ⁅leftBond w.bond + rightBond w.bond, ⁅leftBond w.bond, rightBond w.bond⁆⁆ -
    (rightBond w.witness.bond - leftBond w.witness.bond)

private def expansion (w : IKWeights) : Fin 3 → Fin 3 → Fin 3 → ReshetikhinCondition.Axial.State
  | 0, 0, 2 => (w.p1 • ket 0 0 2) + (w.p2 • ket 0 2 0) + (w.p3 • ket 1 0 1) + (w.p4 • ket 1 1 0)
  | 0, 1, 1 => (w.p5 • ket 0 2 0) + (w.p6 • ket 1 0 1) + (w.p7 • ket 1 1 0) + (w.p8 • ket 2 0 0)
  | 0, 1, 2 => (w.p9 • ket 0 2 1) + -(w.p9 • ket 1 0 2) + (w.p10 • ket 1 2 0) + -(w.p10 • ket 2 0 1)
  | 0, 2, 0 => (w.p2 • ket 0 0 2) + (w.p5 • ket 0 1 1) + (w.p11 • ket 0 2 0) + (w.p12 • ket 1 0 1) + (w.p13 • ket 1 1 0) + (w.p14 • ket 2 0 0)
  | 0, 2, 1 => (w.p9 • ket 0 1 2) + (w.p15 • ket 1 1 1) + (w.p7 • ket 1 2 0) + -(w.p10 • ket 2 1 0)
  | 0, 2, 2 => -(w.p1 • ket 0 2 2) + -(w.p3 • ket 1 2 1) + -(w.p2 • ket 2 0 2) + -(w.p4 • ket 2 1 1)
  | 1, 0, 1 => (w.p3 • ket 0 0 2) + (w.p6 • ket 0 1 1) + (w.p12 • ket 0 2 0) + -(w.p6 • ket 1 1 0) + (w.p16 • ket 2 0 0)
  | 1, 0, 2 => -(w.p9 • ket 0 1 2) + -(w.p15 • ket 1 1 1) + -(w.p7 • ket 2 0 1) + (w.p10 • ket 2 1 0)
  | 1, 1, 0 => (w.p4 • ket 0 0 2) + (w.p7 • ket 0 1 1) + (w.p13 • ket 0 2 0) + -(w.p6 • ket 1 0 1) + (w.p17 • ket 1 1 0)
  | 1, 1, 1 => (w.p15 • ket 0 2 1) + -(w.p15 • ket 1 0 2) + (w.p18 • ket 1 2 0) + -(w.p18 • ket 2 0 1)
  | 1, 1, 2 => -(w.p6 • ket 1 2 1) + -(w.p5 • ket 2 0 2) + -(w.p7 • ket 2 1 1) + -(w.p8 • ket 2 2 0)
  | 1, 2, 0 => (w.p10 • ket 0 1 2) + (w.p7 • ket 0 2 1) + (w.p18 • ket 1 1 1) + (w.p19 • ket 2 1 0)
  | 1, 2, 1 => -(w.p3 • ket 0 2 2) + -(w.p6 • ket 1 1 2) + -(w.p12 • ket 2 0 2) + (w.p6 • ket 2 1 1) + -(w.p16 • ket 2 2 0)
  | 2, 0, 0 => (w.p8 • ket 0 1 1) + (w.p14 • ket 0 2 0) + (w.p16 • ket 1 0 1) + (w.p20 • ket 2 0 0)
  | 2, 0, 1 => -(w.p10 • ket 0 1 2) + -(w.p7 • ket 1 0 2) + -(w.p18 • ket 1 1 1) + -(w.p19 • ket 2 1 0)
  | 2, 0, 2 => -(w.p2 • ket 0 2 2) + -(w.p5 • ket 1 1 2) + -(w.p12 • ket 1 2 1) + -(w.p11 • ket 2 0 2) + -(w.p13 • ket 2 1 1) + -(w.p14 • ket 2 2 0)
  | 2, 1, 0 => -(w.p10 • ket 0 2 1) + (w.p10 • ket 1 0 2) + (w.p19 • ket 1 2 0) + -(w.p19 • ket 2 0 1)
  | 2, 1, 1 => -(w.p4 • ket 0 2 2) + -(w.p7 • ket 1 1 2) + (w.p6 • ket 1 2 1) + -(w.p13 • ket 2 0 2) + -(w.p17 • ket 2 1 1)
  | 2, 2, 0 => -(w.p8 • ket 1 1 2) + -(w.p16 • ket 1 2 1) + -(w.p14 • ket 2 0 2) + -(w.p20 • ket 2 2 0)
  | _, _, _ => 0

private theorem left_act (w : IKWeights) (i j k : Fin 3) :
    leftBond w.bond *ᵥ ket i j k = w.act (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [bond, act, ket_apply, h]

private theorem right_act (w : IKWeights) (i j k : Fin 3) :
    rightBond w.bond *ᵥ ket i j k = w.act (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [bond, act, ket_apply, h]

set_option maxHeartbeats 800000 in
-- Expand 27 sparse three-site columns of the abstract eight-weight residual.
private theorem columns (w : IKWeights) (i j k : Fin 3) :
    w.residual *ᵥ ket i j k = w.expansion i j k := by
  revert i j k
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [residual, Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      left_act, right_act, act, expansion, witness,
      p1, p2, p3, p4, p5, p6, p7, p8, p9, p10,
      p11, p12, p13, p14, p15, p16, p17, p18, p19, p20] <;>
    module

private theorem identity_of_vanish (w : IKWeights) (h : w.Vanish) :
    LocalIdentity w.bond w.witness.bond := by
  suffices w.residual = 0 from sub_eq_zero.mp this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  have hz (i j k : Fin 3) : w.expansion i j k = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [expansion, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
            h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  simpa only [ket, hs, hz, Matrix.zero_mulVec] using w.columns (s 0) (s 1) (s 2)

private theorem comm_012_120 (w : IKWeights) :
    ⁅leftBond w.bond, rightBond w.bond⁆ ![0, 1, 2] ![1, 2, 0] = w.e * w.r := by
  have hcol : ⁅leftBond w.bond, rightBond w.bond⁆ ![0, 1, 2] ![1, 2, 0] =
      (⁅leftBond w.bond, rightBond w.bond⁆ *ᵥ ket 1 2 0) ![0, 1, 2] := by
    rw [ket, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol]
  simp only [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, left_act, right_act, act,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  norm_num

end IKWeights

private def ikWeights (u : ℂ) : IKWeights :=
  ⟨(u ^ 4 + 1) * (u ^ 4 - u ^ 2 + 1),
   (u ^ 2 - 1) * (u ^ 6 + 2 * u ^ 2 + 1),
   -(u ^ 2 - 1) * (u ^ 6 + 2 * u ^ 4 + 1),
   -(u ^ 4 + 1) * (u ^ 4 - 3 * u ^ 2 + 1),
   2 * u ^ 2 * (u ^ 4 - u ^ 2 + 1),
   -2 * u * (u ^ 2 - 1),
   2 * u ^ 5 * (u ^ 2 - 1),
   2 * u ^ 4⟩

private theorem ikWeights_vanish (u : ℂ) : (ikWeights u).Vanish := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ikWeights,
      IKWeights.p1, IKWeights.p2, IKWeights.p3, IKWeights.p4, IKWeights.p5,
      IKWeights.p6, IKWeights.p7, IKWeights.p8, IKWeights.p9, IKWeights.p10,
      IKWeights.p11, IKWeights.p12, IKWeights.p13, IKWeights.p14, IKWeights.p15,
      IKWeights.p16, IKWeights.p17, IKWeights.p18, IKWeights.p19, IKWeights.p20] <;>
    ring

-- Reduce the 81 entries of the gauged Izergin-Korepin bond into IKWeights at u = exp η
-- by proving the 10 distinct blockEntries identities once.
private theorem ik_gauged_eq {p : Parameters} {tR η : ℝ}
    (hk : p.K = orientedBlocks (tR * (Real.cosh (3 * η) + Real.sinh (2 * η) ^ 2) / 2)
      (tR * (Real.cosh (3 * η) - Real.sinh (2 * η) ^ 2) / 2)
      (tR * Real.sinh (4 * η) / 4)
      (tR * (Real.cosh (5 * η) + Real.cosh (3 * η)) / 4)
      (tR * Real.cosh η / 2)
      (tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 6)
      (tR * (4 * Real.cosh η + 3 * Real.cosh (3 * η) - Real.cosh (5 * η)) / 36))
    (hv : p.v = diagonalField 0 (tR *
      (2 * Real.cosh (5 * η) + Real.cosh η - 3 * Real.cosh (3 * η)) / 9)) :
    let u : ℂ := (Real.exp η : ℂ)
    let g_val : ℝ := tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 3
    gauged p g_val =
      ((tR : ℂ) * (u ^ 2 + 1) / (4 * u ^ 5)) • (ikWeights u).bond +
      (-((tR : ℂ) * (u ^ 2 + 1) * (u ^ 8 - u ^ 6 + 6 * u ^ 4 - u ^ 2 + 1)) / (36 * u ^ 5)) •
        (1 : Bond) := by
  intro u g_val
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos η).ne'
  have he : Complex.exp (η : ℂ) = u := by simp [u, Complex.ofReal_exp]
  have hne (n : ℕ) : Complex.exp ((n : ℂ) * (η : ℂ)) = u ^ n := by
    rw [Complex.exp_nat_mul, he]
  have hneg (n : ℕ) : Complex.exp (-((n : ℂ) * (η : ℂ))) = (u ^ n)⁻¹ := by
    rw [Complex.exp_neg, hne]
  have hc1 : (Real.cosh η : ℂ) = (u + u⁻¹) / 2 := by
    rw [Complex.ofReal_cosh, Complex.cosh, Complex.exp_neg, he]
  have hc3 : (Real.cosh (3 * η) : ℂ) = (u ^ 3 + (u ^ 3)⁻¹) / 2 := by
    rw [Complex.ofReal_cosh]; push_cast; rw [Complex.cosh]; congr 1
    simpa using congrArg₂ (· + ·) (hne 3) (hneg 3)
  have hc5 : (Real.cosh (5 * η) : ℂ) = (u ^ 5 + (u ^ 5)⁻¹) / 2 := by
    rw [Complex.ofReal_cosh]; push_cast; rw [Complex.cosh]; congr 1
    simpa using congrArg₂ (· + ·) (hne 5) (hneg 5)
  have hs2 : (Real.sinh (2 * η) : ℂ) = (u ^ 2 - (u ^ 2)⁻¹) / 2 := by
    rw [Complex.ofReal_sinh]; push_cast; rw [Complex.sinh]; congr 1
    simpa using congrArg₂ (· - ·) (hne 2) (hneg 2)
  have hs4 : (Real.sinh (4 * η) : ℂ) = (u ^ 4 - (u ^ 4)⁻¹) / 2 := by
    rw [Complex.ofReal_sinh]; push_cast; rw [Complex.sinh]; congr 1
    simpa using congrArg₂ (· - ·) (hne 4) (hneg 4)
  set A : ℂ := ((tR * (Real.cosh (3 * η) + Real.sinh (2 * η) ^ 2) / 2 : ℝ) : ℂ)
  set B : ℂ := ((tR * (Real.cosh (3 * η) - Real.sinh (2 * η) ^ 2) / 2 : ℝ) : ℂ)
  set C : ℂ := ((tR * Real.sinh (4 * η) / 4 : ℝ) : ℂ)
  set D : ℂ := ((tR * (Real.cosh (5 * η) + Real.cosh (3 * η)) / 4 : ℝ) : ℂ)
  set E : ℂ := ((tR * Real.cosh η / 2 : ℝ) : ℂ)
  set F : ℂ := ((tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 6 : ℝ) : ℂ)
  set L : ℂ := ((tR * (4 * Real.cosh η + 3 * Real.cosh (3 * η) - Real.cosh (5 * η)) / 36 : ℝ) : ℂ)
  set H : ℂ := ((tR * (2 * Real.cosh (5 * η) + Real.cosh η - 3 * Real.cosh (3 * η)) / 9 : ℝ) : ℂ)
  set G : ℂ := (g_val : ℂ)
  set α : ℂ := (tR : ℂ) * (u ^ 2 + 1) / (4 * u ^ 5)
  set sh : ℂ := -((tR : ℂ) * (u ^ 2 + 1) * (u ^ 8 - u ^ 6 + 6 * u ^ 4 - u ^ 2 + 1)) / (36 * u ^ 5)
  have hA : A = (tR : ℂ) * ((u ^ 3 + (u ^ 3)⁻¹) / 2 + ((u ^ 2 - (u ^ 2)⁻¹) / 2) ^ 2) / 2 := by
    simp only [A, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat, hc3, hs2]
  have hB : B = (tR : ℂ) * ((u ^ 3 + (u ^ 3)⁻¹) / 2 - ((u ^ 2 - (u ^ 2)⁻¹) / 2) ^ 2) / 2 := by
    simp only [B, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, hc3, hs2]
  have hC : C = (tR : ℂ) * ((u ^ 4 - (u ^ 4)⁻¹) / 2) / 4 := by
    simp only [C, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hs4]
  have hD : D = (tR : ℂ) * ((u ^ 5 + (u ^ 5)⁻¹) / 2 + (u ^ 3 + (u ^ 3)⁻¹) / 2) / 4 := by
    simp only [D, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, hc5, hc3]
  have hE : E = (tR : ℂ) * ((u + u⁻¹) / 2) / 2 := by
    simp only [E, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hc1]
  have hF : F = (tR : ℂ) * ((u ^ 2 - (u ^ 2)⁻¹) / 2) *
      ((u ^ 3 + (u ^ 3)⁻¹) / 2 + (u + u⁻¹) / 2) / 6 := by
    simp only [F, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, hs2, hc3, hc1]
  have hL : L = (tR : ℂ) * (4 * ((u + u⁻¹) / 2) + 3 * ((u ^ 3 + (u ^ 3)⁻¹) / 2) -
      (u ^ 5 + (u ^ 5)⁻¹) / 2) / 36 := by
    simp only [L, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_ofNat, hc1, hc3, hc5]
  have hH : H = (tR : ℂ) * (2 * ((u ^ 5 + (u ^ 5)⁻¹) / 2) + (u + u⁻¹) / 2 -
      3 * ((u ^ 3 + (u ^ 3)⁻¹) / 2)) / 9 := by
    simp only [H, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_ofNat, hc5, hc1, hc3]
  have hG : G = (tR : ℂ) * ((u ^ 2 - (u ^ 2)⁻¹) / 2) *
      ((u ^ 3 + (u ^ 3)⁻¹) / 2 + (u + u⁻¹) / 2) / 3 := by
    simp only [G, g_val, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, hs2, hc3, hc1]
  have e00 : D + H + L = α * (ikWeights u).a + sh := by
    simp only [hD, hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e01 : -(2 * F) + G - H / 2 - 2 * L = sh := by
    simp only [hF, hG, hH, hL, sh]; field_simp [hu]; ring
  have e10 : 2 * F - G - H / 2 - 2 * L = sh := by
    simp only [hF, hG, hH, hL, sh]; field_simp [hu]; ring
  have e01_10 : A + B = α * (ikWeights u).r := by
    simp only [hA, hB, α, ikWeights]; field_simp [hu]; ring
  have e02 : -D + 2 * F + 2 * G + H + L = α * (ikWeights u).b₀ + sh := by
    simp only [hD, hF, hG, hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e20 : -D - 2 * F - 2 * G + H + L = α * (ikWeights u).b₂ + sh := by
    simp only [hD, hF, hG, hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e11 : -(2 * H) + 4 * L = α * (ikWeights u).d + sh := by
    simp only [hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e02_11 : A - B - 2 * C = α * (ikWeights u).q₀ := by
    simp only [hA, hB, hC, α, ikWeights]; field_simp [hu]; ring
  have e11_20 : A - B + 2 * C = α * (ikWeights u).q₂ := by
    simp only [hA, hB, hC, α, ikWeights]; field_simp [hu]; ring
  have e02_20 : 2 * E = α * (ikWeights u).e := by
    simp only [hE, α, ikWeights]; field_simp [hu]; ring
  ext x y
  rw [gauged_entries hk hv]
  change blockEntries A B C D E F L H G (x 0) (x 1) (y 0) (y 1) =
    (α • (ikWeights u).bond + sh • (1 : Bond)) x y
  simp only [IKWeights.bond, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, pair_eq_iff]
  generalize x 0 = i, x 1 = j, y 0 = k, y 1 = m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    simp [blockEntries, IKWeights.act, e00, e01, e10, e01_10, e02, e20, e11, e02_11, e11_20, e02_20]

private theorem izerginKorepin_both (p : Parameters) (hp : izerginKorepin p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) ∧
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨l, η, hlη, hk, hv⟩ := hp
  let tR : ℝ := l / Real.cosh (3 * η)
  let g_val : ℝ := tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 3
  let uR : ℝ := Real.exp η
  let u : ℂ := (uR : ℂ)
  have hg_eq := ik_gauged_eq (tR := tR) hk hv
  have hres : Lean4QIntegrability.ReshetikhinCondition.Satisfies (periodic.family p) := by
    refine ⟨gauged p g_val, gauged_isBondDensity p g_val,
      ((tR : ℂ) * (u ^ 2 + 1) / (4 * u ^ 5)) ^ 3 • (ikWeights u).witness.bond, ?_⟩
    rw [hg_eq]
    exact lift_identity ((ikWeights u).identity_of_vanish (ikWeights_vanish u)) _ _
  have hl : l ≠ 0 := left_ne_zero_of_mul hlη
  have ht : (tR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hl (Real.cosh_pos _).ne')
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos η).ne'
  have hu2p1 : u ^ 2 + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < uR ^ 2 + 1 := by positivity
    simpa [u] using Complex.ofReal_ne_zero.mpr hpos.ne'
  have hu4 : u ^ 4 - u ^ 2 + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < uR ^ 4 - uR ^ 2 + 1 := by
      have : uR ^ 4 - uR ^ 2 + 1 = (uR ^ 2 - 1 / 2) ^ 2 + 3 / 4 := by ring
      rw [this]; positivity
    simpa [u] using Complex.ofReal_ne_zero.mpr hpos.ne'
  have hα : (tR : ℂ) * (u ^ 2 + 1) / (4 * u ^ 5) ≠ 0 :=
    div_ne_zero (mul_ne_zero ht hu2p1) (mul_ne_zero (by norm_num) (pow_ne_zero 5 hu))
  refine of_reshetikhin p hres
    (X' := (1 / 2 : ℂ) • potential p + (g_val : ℂ) • Spin.sz 2)
    (Y' := (1 / 2 : ℂ) • potential p - (g_val : ℂ) • Spin.sz 2)
    (c := 0) (s0 := ![0, 1, 2]) (t0 := ![1, 2, 0]) (by decide) (by decide) (by decide) ?_
  rw [← gauged_decomp p (g_val : ℂ), zero_smul, add_zero, hg_eq, lie_affine_bonds,
    Matrix.smul_apply, smul_eq_mul, IKWeights.comm_012_120]
  simp only [ikWeights]
  have her : (2 * u ^ 4) * (2 * u ^ 2 * (u ^ 4 - u ^ 2 + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hu))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) hu4)
  exact mul_ne_zero (pow_ne_zero 2 hα) her

public theorem periodicIzerginKorepin :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.izerginKorepin where
  nonempty := by
    refine ⟨⟨orientedBlocks
      ((1 / Real.cosh (3 * 1)) * (Real.cosh (3 * 1) + Real.sinh (2 * 1) ^ 2) / 2)
      ((1 / Real.cosh (3 * 1)) * (Real.cosh (3 * 1) - Real.sinh (2 * 1) ^ 2) / 2)
      ((1 / Real.cosh (3 * 1)) * Real.sinh (4 * 1) / 4)
      ((1 / Real.cosh (3 * 1)) * (Real.cosh (5 * 1) + Real.cosh (3 * 1)) / 4)
      ((1 / Real.cosh (3 * 1)) * Real.cosh 1 / 2)
      ((1 / Real.cosh (3 * 1)) * Real.sinh (2 * 1) * (Real.cosh (3 * 1) + Real.cosh 1) / 6)
      ((1 / Real.cosh (3 * 1)) * (4 * Real.cosh 1 + 3 * Real.cosh (3 * 1) - Real.cosh (5 * 1)) / 36),
      diagonalField 0 ((1 / Real.cosh (3 * 1)) *
        (2 * Real.cosh (5 * 1) + Real.cosh 1 - 3 * Real.cosh (3 * 1)) / 9)⟩,
      1, 1, by norm_num, rfl, rfl⟩
  applicable p hp := (izerginKorepin_both p hp).1
  satisfies p hp := (izerginKorepin_both p hp).2

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
