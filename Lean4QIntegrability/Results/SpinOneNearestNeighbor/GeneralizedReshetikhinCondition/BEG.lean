module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Periodic `GeneralizedReshetikhinCondition` fails on `SpinOneNearestNeighbor.beg`.

The Blume–Emery–Griffiths exchange has `K 4 4 ≠ 0` and vanishes outside `(2, 2)` and `(4, 4)`.
Hence every periodic bond density has diagonal strict two-site part
`u = K 2 2 • (Z ⊗ Z) + K 4 4 • (T₅ ⊗ T₅)`, whose `(1, 1)` diagonal entry equals
`4 * K 4 4 ≠ 0`, placing every `beg` family in scope. Because adjacent diagonal bonds commute
(`⁅leftBond u, rightBond u⁆ = 0`), every candidate charge `charge h₃ u A` collapses into
`Chain.rangeLE (Fin 3) .periodic N 2`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open Lean4QIntegrability.HokkyoNonintegrability (translationInvariant_sum)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond
  leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

private abbrev Site := Spin.Mat 2
private abbrev Bond := Op (Fin 3) (Fin 2)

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

private theorem canonDens_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (canonDens p) := by
  constructor
  · apply Matrix.IsHermitian.add (bondDensity_isHermitian p)
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1; funext i
    by_cases h : i = 0 <;> simp [Function.update, h, (pot_herm p).eq]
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

private theorem strictPart_site0 (M : Site) : strictPart (Op.site M (0 : Fin 2)) = 0 := by
  have htr0 : (Op.site M (0 : Fin 2)).trace = 3 * M.trace := by
    have eq : Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
      ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [eq, trace_t2, Matrix.trace_one, Fintype.card_fin]; ring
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

private theorem strictPart_canonDens (p : Parameters) :
    strictPart (canonDens p) = bondDensity p := by
  rw [canonDens, strictPart_add, strictPart_site0, add_zero]
  simp only [bondDensity, strictPart_sum, strictPart_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [strictPart_t2_traceless (generator a) (generator b) (gen_trace a) (gen_trace b)]

private theorem beg_bond_eq {p : Parameters}
    (hoff : ∀ i j, (i, j) ≠ (2, 2) → (i, j) ≠ (4, 4) → p.K i j = 0) :
    bondDensity p =
      (p.K 2 2 : ℂ) • Op.tensor ![generator 2, generator 2] +
      (p.K 4 4 : ℂ) • Op.tensor ![generator 4, generator 4] := by
  unfold bondDensity
  have hrow (a : Fin 8) :
      (∑ b : Fin 8, (p.K a b : ℂ) • Op.tensor ![generator a, generator b]) =
      if a = 2 then (p.K 2 2 : ℂ) • Op.tensor ![generator 2, generator 2]
      else if a = 4 then (p.K 4 4 : ℂ) • Op.tensor ![generator 4, generator 4]
      else 0 := by
    by_cases h2 : a = 2
    · subst h2; simp only [↓reduceIte]
      rw [Finset.sum_eq_single 2]
      · intro b _ hb; simp [hoff 2 b (by simp [hb]) (by simp)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h4 : a = 4
      · subst h4; simp only [h2, ↓reduceIte]
        rw [Finset.sum_eq_single 4]
        · intro b _ hb; simp [hoff 4 b (by simp) (by simp [hb])]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h2, h4, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hoff a b (fun eq => h2 (congrArg Prod.fst eq)) (fun eq => h4 (congrArg Prod.fst eq))]
  simp only [hrow]
  simp [Fin.sum_univ_eight]

private theorem gen2_diag (i j : Fin 3) (h : i ≠ j) : generator 2 i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [generator, Spin.sz, Spin.Level]

private theorem gen4_diag (i j : Fin 3) (h : i ≠ j) : generator 4 i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction |
    norm_num [generator, Spin.sz, Spin.Level, Matrix.mul_apply, Fin.sum_univ_three]

private theorem beg_bond_diag {p : Parameters}
    (hoff : ∀ i j, (i, j) ≠ (2, 2) → (i, j) ≠ (4, 4) → p.K i j = 0)
    {s t : Fin 2 → Fin 3} (hst : s ≠ t) : bondDensity p s t = 0 := by
  rw [beg_bond_eq hoff]
  have h01 : s 0 ≠ t 0 ∨ s 1 ≠ t 1 := by
    by_contra hall; push Not at hall
    exact hst (funext fun i => by fin_cases i <;> [exact hall.1; exact hall.2])
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Op.tensor_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases h01 with h0 | h1
  · simp [gen2_diag _ _ h0, gen4_diag _ _ h0]
  · simp [gen2_diag _ _ h1, gen4_diag _ _ h1]

private theorem beg_bond_ne_zero {p : Parameters} (hp : beg p) : bondDensity p ≠ 0 := by
  obtain ⟨h44, hoff, _⟩ := hp
  intro hzero
  have h11 := congrArg (fun M : Bond => M ![1, 1] ![1, 1]) hzero
  rw [beg_bond_eq hoff] at h11
  have hval : ((p.K 2 2 : ℂ) • Op.tensor ![generator 2, generator 2] +
      (p.K 4 4 : ℂ) • Op.tensor ![generator 4, generator 4]) ![1, 1] ![1, 1] =
      4 * (p.K 4 4 : ℂ) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hg2 : generator 2 1 1 = 0 := by norm_num [generator, Spin.sz, Spin.Level]
    have hg4 : generator 4 1 1 = -2 := by
      norm_num [generator, Spin.sz, Spin.Level, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hg2, hg4]; ring
  rw [hval, Matrix.zero_apply] at h11
  exact h44 (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left (by norm_num)))

private theorem lie_diag_bonds {u : Bond} (hdiag : ∀ s t, s ≠ t → u s t = 0) :
    ⁅leftBond u, rightBond u⁆ = 0 := by
  have hl : ∀ s t : Fin 3 → Fin 3, s ≠ t → leftBond u s t = 0 := by
    intro s t hne
    rw [leftBond_apply]
    split_ifs with h2
    · apply hdiag
      intro heq
      apply hne; funext i; fin_cases i
      · exact congrFun heq 0
      · exact congrFun heq 1
      · exact h2
    · rfl
  have hr : ∀ s t : Fin 3 → Fin 3, s ≠ t → rightBond u s t = 0 := by
    intro s t hne
    rw [rightBond_apply]
    split_ifs with h0
    · apply hdiag
      intro heq
      apply hne; funext i; fin_cases i
      · exact h0
      · exact congrFun heq 0
      · exact congrFun heq 1
    · rfl
  rw [Ring.lie_def]
  ext s t
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single s (fun k _ hk => by rw [hl s k hk.symm, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single t (fun k _ hk => by rw [hl k t hk, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hst : s = t
  · subst hst; ring
  · rw [hr s t hst, mul_zero, zero_mul, sub_self]

public theorem periodicBEG :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.beg where
  nonempty := by
    let K : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => if i = 4 ∧ j = 4 then 1 else 0
    refine ⟨⟨K, 0⟩, by simp [K], fun i j _ h4 => ?_, fun _ _ _ => rfl⟩
    simp only [K, Matrix.of_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩; exact absurd rfl h4
  applicable p hp := by
    refine ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, ?_,
      canonDens p, canonDens_isBondDensity p, ?_⟩
    · intro N hN
      refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
      rw [← (canonDens_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
      exact translationInvariant_sum _ _
    · change strictPart (canonDens p) ≠ 0
      rw [strictPart_canonDens p]
      exact beg_bond_ne_zero hp
  satisfies p hp hSat := by
    obtain ⟨A, _, B, h6, hcharge⟩ := hSat (canonDens p) (canonDens_isBondDensity p)
    have hBmem : B ∈ (periodic.family p).sizes := show 2 ≤ B by omega
    obtain ⟨_, hnot2, _⟩ := hcharge B hBmem le_rfl
    apply hnot2
    change charge ((by decide : 3 ≤ 6).trans h6) (strictPart (canonDens p)) A ∈
      Chain.rangeLE (Fin 3) .periodic B 2
    rw [strictPart_canonDens p]
    unfold charge
    rw [lie_diag_bonds (fun _ _ hne => beg_bond_diag hp.2.1 hne)]
    have hts0 : Chain.translationSum .periodic ((by decide : 3 ≤ 6).trans h6)
        (0 : Op (Fin 3) (Fin 3)) = 0 := by
      simp [Chain.translationSum, Op.embed_zero]
    rw [hts0, smul_zero, zero_add]
    exact Chain.translationSum_mem_rangeLE _ le_rfl A

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
