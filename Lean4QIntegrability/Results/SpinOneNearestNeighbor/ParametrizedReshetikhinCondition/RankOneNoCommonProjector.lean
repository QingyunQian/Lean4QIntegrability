module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.RankOneAlgebra
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.RankOneSpectral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Refutation of `ParametrizedReshetikhinCondition` on the periodic subdomain
`rankOneNoCommonProjector` of `SpinOneNearestNeighbor`.

1. Unitary diagonalization turns `axis n` into `Z = diag(1, 0, -1)` and `potential p` into a
   traceless Hermitian matrix `V` with at least two nonzero off-diagonal entries among
   `V 0 1, V 1 2, V 0 2`.
2. From the `N = 3` periodic bond sum, `g 0 = hFull c Z V G + s • 1`.
3. Closedness of the finite-dimensional telescoping subspace `Vtel` differentiates
   `dcOp (g t) + i • Li (g t) (g' t) ∈ Vtel` at `t = 0` without assuming differentiability of
   `K(t)`, giving `dcOp (g 0) + i • Li (g 0) (g' 0) ∈ Vtel` and
   `Dop (g 0) (g' 0) + i • Li (g 0) (g'' 0) ∈ Vtel`.
4. Classifying `ker(Li (hSym c Z V) mod Vtel)` fixes `g' 0 = i • E0r + β • h₀ + hGauge B + γ • 1`.
5. Exact associative-algebra elimination removes `β`, `B`, `γ`, and `G`, reducing the derivative
   identity to `leftBond (XY c Z V) + Li (hSym c Z V) R ∈ Vtel`.
6. Strict-3 traces constrain `R` so that symmetrized off-diagonal `pairSum` probes annihilate
   both `Li (hSym c Z V) R` and `XYdiag c Z V`, leaving six algebraic equations on `V` whose
   three cases each force a contradiction. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.ParametrizedReshetikhinCondition (LocalIdentity)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section

/-! ### Trace probes and `Eij`/`Zdiag`/`Qdiag` identities -/

private theorem zval_sub_ne_zero {a b : Fin 3} (h : a ≠ b) : zval a - zval b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | norm_num [zval]

private theorem Li_sum_right {ι : Type*} (h : Bond) (s : Finset ι) (f : ι → Bond) :
    Li h (∑ i ∈ s, f i) = ∑ i ∈ s, Li h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Li, leftBond_zero, rightBond_zero, lie_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Li_add_right, ih]

private theorem trace_t3 (A B C : Site) : (t3 A B C).trace = A.trace * B.trace * C.trace := by
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun s => (s 2, s 1, s 0)
      invFun := fun p => ![p.2.2, p.2.1, p.1]
      left_inv := fun s => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  calc
    (t3 A B C).trace = ∑ s : Fin 3 → Fin 3, A (s 0) (s 0) * B (s 1) (s 1) * C (s 2) (s 2) := by
      simp [t3, Matrix.trace, Matrix.diag_apply, Op.tensor_apply, Fin.prod_univ_three]
    _ = ∑ p : Fin 3 × Fin 3 × Fin 3, A p.2.2 p.2.2 * B p.2.1 p.2.1 * C p.1 p.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ c : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3, A a a * B b b * C c c := by
      simp only [Fintype.sum_prod_type]
    _ = (∑ a : Fin 3, A a a) * (∑ b : Fin 3, B b b) * (∑ c : Fin 3, C c c) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ = A.trace * B.trace * C.trace := rfl

private theorem trace_Eij (a b : Fin 3) : (Eij a b).trace = if a = b then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Eij, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · simp only [hab, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ => by
      by_cases hi : a = i
      · subst hi; simp [Ne.symm hab]
      · simp [hi]

private theorem trace_Eij_ne {a b : Fin 3} (h : a ≠ b) : (Eij a b).trace = 0 := by
  rw [trace_Eij, ite_eq_right h]

private theorem trace_Eij_mul (a b : Fin 3) (M : Site) : (Eij b a * M).trace = M a b := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Eij, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hi]
  · simp

private theorem trace_mul_Eij (a b : Fin 3) (M : Site) : (M * Eij b a).trace = M a b := by
  rw [Matrix.trace_mul_comm, trace_Eij_mul]

private theorem trace_Eij_Eij (a b c d : Fin 3) :
    (Eij b a * Eij c d).trace = if a = c ∧ b = d then 1 else 0 := by
  rw [trace_Eij_mul, Eij, Matrix.single_apply]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

private theorem lie_Zdiag_Eij (a b : Fin 3) : ⁅Zdiag, Eij a b⁆ = (zval a - zval b) • Eij a b := by
  ext i j
  simp only [Ring.lie_def, Matrix.sub_apply, Zdiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Eij, Matrix.single_apply, zval]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; ring
  · ring

private theorem Zdiag_mul_Qdiag_comm : Zdiag * Qdiag = Qdiag * Zdiag := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Zdiag, Qdiag, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_Zdiag_sq : (Zdiag * Zdiag).trace = 2 := by
  norm_num [Zdiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_Qdiag_sq : (Qdiag * Qdiag).trace = 6 := by
  norm_num [Qdiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_Zdiag_Qdiag : (Zdiag * Qdiag).trace = 0 := by
  norm_num [Zdiag, Qdiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_Qdiag_Zdiag : (Qdiag * Zdiag).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_Zdiag_Qdiag]

private theorem trace_Qdiag_Zsq : (Qdiag * (Zdiag * Zdiag)).trace = 2 := by
  norm_num [Zdiag, Qdiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_Eij_diag {a b : Fin 3} (h : a ≠ b) (v : Fin 3 → ℂ) :
    (Eij b a * Matrix.diagonal v).trace = 0 := by
  rw [trace_Eij_mul, Matrix.diagonal_apply_ne _ h]

private theorem trace_Eij_Zdiag {a b : Fin 3} (h : a ≠ b) : (Eij b a * Zdiag).trace = 0 :=
  trace_Eij_diag h _

private theorem trace_Eij_Qdiag {a b : Fin 3} (h : a ≠ b) : (Eij b a * Qdiag).trace = 0 :=
  trace_Eij_diag h _

private theorem trace_Eij_Zsq {a b : Fin 3} (h : a ≠ b) :
    (Eij b a * (Zdiag * Zdiag)).trace = 0 := by
  rw [trace_Eij_mul]
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl h | norm_num [Zdiag, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_Eij_Zcube {a b : Fin 3} (h : a ≠ b) :
    (Eij b a * (Zdiag * Zdiag * Zdiag)).trace = 0 := by
  rw [trace_Eij_mul]
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl h | norm_num [Zdiag, Matrix.mul_apply, Fin.sum_univ_three]

private theorem trace_t2_Eij_mul (a1 b1 a2 b2 : Fin 3) (M : Bond) :
    (t2 (Eij b1 a1) (Eij b2 a2) * M).trace = M ![a1, a2] ![b1, b2] := by
  conv_lhs => rw [bond_eq_sum_Eij M]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    t2_mul, trace_t2, trace_Eij_Eij]
  rw [Finset.sum_eq_single a1]
  · rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single b2]
        · simp
        · intro d _ hd; simp [Ne.symm hd]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hb]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun d _ => by simp [Ne.symm ha]
  · simp

private theorem trace_strict3_leftBond {A B C : Site} (hC : C.trace = 0) (M : Bond) :
    (t3 A B C * leftBond M).trace = 0 := by
  rw [bond_eq_sum_Eij M]
  simp only [leftBond_sum, leftBond_smul, leftBond_t2, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.trace_smul, t3_mul, trace_t3, mul_one, hC, mul_zero, smul_zero,
    Finset.sum_const_zero]

private theorem trace_strict3_rightBond {A B C : Site} (hA : A.trace = 0) (M : Bond) :
    (t3 A B C * rightBond M).trace = 0 := by
  rw [bond_eq_sum_Eij M]
  simp only [rightBond_sum, rightBond_smul, rightBond_t2, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.trace_smul, t3_mul, trace_t3, mul_one, hA, zero_mul, smul_zero,
    Finset.sum_const_zero]

private theorem trace_strict3_mem_Vtel {A B C : Site} (hA : A.trace = 0) (hC : C.trace = 0)
    {X : Triple} (hX : X ∈ Vtel) : (t3 A B C * X).trace = 0 := by
  obtain ⟨K, rfl⟩ := hX
  change (t3 A B C * (rightBond K - leftBond K)).trace = 0
  rw [mul_sub, Matrix.trace_sub, trace_strict3_rightBond hA, trace_strict3_leftBond hC, sub_zero]

private def pairSum (A B : Site) : Triple := t3 A B 1 + t3 1 A B
private def symPairSum (A B : Site) : Triple := pairSum A B + pairSum B A
private def singleSum (A : Site) : Triple := t3 A 1 1 + t3 1 A 1 + t3 1 1 A

private theorem trace_pairSum_leftBond {A B : Site} (hB : B.trace = 0) (M : Bond) :
    (pairSum A B * leftBond M).trace = 3 * (t2 A B * M).trace := by
  rw [bond_eq_sum_Eij M]
  simp only [pairSum, add_mul, Matrix.trace_add, leftBond_sum, leftBond_smul, leftBond_t2,
    Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    t3_mul, t2_mul, trace_t3, trace_t2, mul_one, one_mul, Matrix.trace_one, Fintype.card_fin,
    hB, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem trace_pairSum_rightBond {A B : Site} (hA : A.trace = 0) (M : Bond) :
    (pairSum A B * rightBond M).trace = 3 * (t2 A B * M).trace := by
  rw [bond_eq_sum_Eij M]
  simp only [pairSum, add_mul, Matrix.trace_add, rightBond_sum, rightBond_smul, rightBond_t2,
    Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    t3_mul, t2_mul, trace_t3, trace_t2, mul_one, one_mul, Matrix.trace_one, Fintype.card_fin,
    hA, zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem trace_pairSum_mem_Vtel {A B : Site} (hA : A.trace = 0) (hB : B.trace = 0)
    {X : Triple} (hX : X ∈ Vtel) : (pairSum A B * X).trace = 0 := by
  obtain ⟨K, rfl⟩ := hX
  change (pairSum A B * (rightBond K - leftBond K)).trace = 0
  rw [mul_sub, Matrix.trace_sub, trace_pairSum_rightBond hA, trace_pairSum_leftBond hB, sub_self]

private theorem trace_symPairSum_mem_Vtel {A B : Site} (hA : A.trace = 0) (hB : B.trace = 0)
    {X : Triple} (hX : X ∈ Vtel) : (symPairSum A B * X).trace = 0 := by
  rw [symPairSum, add_mul, Matrix.trace_add, trace_pairSum_mem_Vtel hA hB hX,
    trace_pairSum_mem_Vtel hB hA hX, add_zero]

private theorem trace_singleSum_mem_Vtel (A : Site) {X : Triple} (hX : X ∈ Vtel) :
    (singleSum A * X).trace = 0 := by
  obtain ⟨K, rfl⟩ := hX
  change (singleSum A * (rightBond K - leftBond K)).trace = 0
  rw [bond_eq_sum_Eij K]
  simp only [rightBond_sum, leftBond_sum, rightBond_smul, leftBond_smul, rightBond_t2, leftBond_t2,
    ← Finset.sum_sub_distrib, ← smul_sub, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  suffices h0 : (singleSum A * (t3 1 (Eij a c) (Eij b d) - t3 (Eij a c) (Eij b d) 1)).trace = 0 by
    rw [h0, mul_zero]
  simp only [singleSum, add_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub, t3_mul, trace_t3,
    mul_one, one_mul, Matrix.trace_one, Fintype.card_fin]
  ring

/-! ### Action of `pairSum` on `Li (hSym c Zdiag V)` -/

private theorem trace_pairSum_Li_hZ_t2 {A B C D : Site}
    (_hA : A.trace = 0) (hB : B.trace = 0) (hC : C.trace = 0) (hD : D.trace = 0) :
    (pairSum A B * Li (hZ Zdiag) (t2 C D)).trace =
      3 * (t2 A B * ⁅t2 Zdiag Zdiag, t2 C D⁆).trace := by
  rw [Li, hZ, ← leftBond_lie, leftBond_t2, rightBond_t2, leftBond_t2, rightBond_t2,
    lie_t3_left_right, lie_t3_right_left, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_pairSum_leftBond hB]
  have h1 : (pairSum A B * t3 Zdiag ⁅Zdiag, C⁆ D).trace = 0 := by
    simp only [pairSum, add_mul, Matrix.trace_add, t3_mul, trace_t3, one_mul,
      Zdiag_trace, hD, mul_zero, zero_mul, add_zero]
  have h2 : (pairSum A B * t3 C ⁅Zdiag, D⁆ Zdiag).trace = 0 := by
    simp only [pairSum, add_mul, Matrix.trace_add, t3_mul, trace_t3, one_mul,
      Zdiag_trace, hC, mul_zero, zero_mul, add_zero]
  rw [h1, h2, add_zero, add_zero]

private theorem trace_pairSum_Li_hV_t2 {A B C D : Site}
    (hA : A.trace = 0) (hB : B.trace = 0) (V : Site) :
    (pairSum A B * Li (hV V) (t2 C D)).trace =
      3 * (t2 A B * (t2 ⁅V, C⁆ D + t2 C ⁅V, D⁆)).trace := by
  have hL : ⁅leftBond (hV V), leftBond (t2 C D)⁆ =
      (1 / 2 : ℂ) • leftBond (t2 ⁅V, C⁆ D + t2 C ⁅V, D⁆) := by
    rw [← leftBond_lie, ← leftBond_smul]; congr 1
    rw [hV, lie_smul_left, lie_add_left]
    congr 1
    simp only [Ring.lie_def, t2_mul, mul_one, one_mul, t2_sub_left, t2_sub_right]
  have hLR : ⁅leftBond (hV V), rightBond (t2 C D)⁆ = (1 / 2 : ℂ) • rightBond (t2 ⁅V, C⁆ D) := by
    simp only [hV, leftBond_smul, leftBond_add, leftBond_t2, rightBond_t2, lie_smul_left,
      lie_add_left, lie_t3_left_right, lie_one_left, t3_zero_mid, zero_add]
  have hRL : ⁅rightBond (hV V), leftBond (t2 C D)⁆ = (1 / 2 : ℂ) • leftBond (t2 C ⁅V, D⁆) := by
    simp only [hV, rightBond_smul, rightBond_add, rightBond_t2, leftBond_t2, lie_smul_left,
      lie_add_left, lie_t3_right_left, lie_one_left, t3_zero_mid, add_zero]
  rw [Li, hL, hLR, hRL, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_pairSum_leftBond hB, trace_pairSum_rightBond hA, trace_pairSum_leftBond hB,
    mul_add, Matrix.trace_add]
  simp only [smul_eq_mul]; ring

private theorem trace_pairSum_Li_hSym_t2 {A B C D : Site}
    (hA : A.trace = 0) (hB : B.trace = 0) (hC : C.trace = 0) (hD : D.trace = 0)
    (c : ℂ) (V : Site) :
    (pairSum A B * Li (hSym c Zdiag V) (t2 C D)).trace =
      3 * c * (t2 A B * ⁅t2 Zdiag Zdiag, t2 C D⁆).trace +
      3 * (t2 A B * (t2 ⁅V, C⁆ D + t2 C ⁅V, D⁆)).trace := by
  rw [hSym, Li_add_left, Li_smul_left, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, trace_pairSum_Li_hZ_t2 hA hB hC hD, trace_pairSum_Li_hV_t2 hA hB V]
  ring

private theorem trace_pairSum_Li_hSym_hV {A B : Site}
    (hA : A.trace = 0) (hB : B.trace = 0) (c : ℂ) (V N : Site) :
    (pairSum A B * Li (hSym c Zdiag V) (hV N)).trace =
      3 * c * (t2 A B * (t2 ⁅Zdiag, N⁆ Zdiag + t2 Zdiag ⁅Zdiag, N⁆)).trace := by
  have h1 : Li (hZ Zdiag) (hV N) =
      (1 / 2 : ℂ) • leftBond (t2 ⁅Zdiag, N⁆ Zdiag + (2 : ℂ) • t2 Zdiag ⁅Zdiag, N⁆) +
      (1 / 2 : ℂ) • rightBond (t2 ⁅Zdiag, N⁆ Zdiag) := by
    have hL : ⁅t3 Zdiag Zdiag 1, t3 N 1 1⁆ = t3 ⁅Zdiag, N⁆ Zdiag 1 := by
      simp only [Ring.lie_def, t3_mul, mul_one, one_mul, t3_sub_left]
    simp only [Li, hZ, hV, leftBond_smul, rightBond_smul, leftBond_add, rightBond_add,
      leftBond_t2, rightBond_t2, lie_smul_right, lie_add_right, lie_t3_left_right,
      lie_t3_right_left, lie_one_right, t3_zero_mid, add_zero, zero_add, hL]
    module
  have h2 : Li (hV V) (hV N) =
      (1 / 4 : ℂ) • (leftBond (t2 ⁅V, N⁆ 1 + (2 : ℂ) • t2 1 ⁅V, N⁆) +
        rightBond (t2 ⁅V, N⁆ 1)) := by
    have hL : ⁅t3 V 1 1, t3 N 1 1⁆ = t3 ⁅V, N⁆ 1 1 := by
      simp only [Ring.lie_def, t3_mul, mul_one, t3_sub_left]
    simp only [Li, hV, leftBond_smul, rightBond_smul, leftBond_add, rightBond_add,
      leftBond_t2, rightBond_t2, lie_smul_left, lie_smul_right, lie_add_left, lie_add_right,
      lie_t3_left_right, lie_t3_right_left, lie_one_left, lie_one_right, t3_zero_mid,
      smul_zero, add_zero, zero_add, hL]
    module
  have hVzero : (pairSum A B * Li (hV V) (hV N)).trace = 0 := by
    rw [h2, Matrix.mul_smul, Matrix.trace_smul, mul_add, Matrix.trace_add,
      trace_pairSum_leftBond hB, trace_pairSum_rightBond hA]
    simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, t2_mul, trace_t2,
      mul_one, hA, hB, mul_zero, zero_mul, smul_zero, add_zero]
  rw [hSym, Li_add_left, Li_smul_left, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, hVzero, add_zero, h1, mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_pairSum_leftBond hB, trace_pairSum_rightBond hA]
  simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### Strict-3 kernel classification (shared by Step 4 and Step 6) -/

private theorem trace_strict3_Li_hV {A B C : Site} (hA : A.trace = 0) (hC : C.trace = 0)
    (V : Site) (Δ : Bond) : (t3 A B C * Li (hV V) Δ).trace = 0 := by
  rw [bond_eq_sum_Eij Δ]
  simp only [Li_sum_right, Li_smul_right, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
  suffices h0 : (t3 A B C * Li (hV V) (t2 (Eij a d) (Eij b e))).trace = 0 by rw [h0, mul_zero]
  have h1 : ⁅leftBond (hV V), leftBond (t2 (Eij a d) (Eij b e))⁆ =
      leftBond ⁅hV V, t2 (Eij a d) (Eij b e)⁆ := (leftBond_lie _ _).symm
  have h2 : ⁅leftBond (hV V), rightBond (t2 (Eij a d) (Eij b e))⁆ =
      (1 / 2 : ℂ) • rightBond (t2 ⁅V, Eij a d⁆ (Eij b e)) := by
    simp only [hV, leftBond_smul, leftBond_add, leftBond_t2, rightBond_t2, lie_smul_left,
      lie_add_left, lie_t3_left_right, lie_one_left, t3_zero_mid, zero_add]
  have h3 : ⁅rightBond (hV V), leftBond (t2 (Eij a d) (Eij b e))⁆ =
      (1 / 2 : ℂ) • leftBond (t2 (Eij a d) ⁅V, Eij b e⁆) := by
    simp only [hV, rightBond_smul, rightBond_add, rightBond_t2, leftBond_t2, lie_smul_left,
      lie_add_left, lie_t3_right_left, lie_one_left, t3_zero_mid, add_zero]
  rw [Li, h1, h2, h3, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_strict3_leftBond hC, trace_strict3_rightBond hA, trace_strict3_leftBond hC]
  simp

private theorem trace_strict3_Li_hZ_oneSite {A B C : Site} (hA : A.trace = 0) (hC : C.trace = 0)
    (M1 M2 : Site) (γ : ℂ) :
    (t3 A B C * Li (hZ Zdiag) (t2 M1 1 + t2 1 M2 + γ • 1)).trace = 0 := by
  have h1 : Li (hZ Zdiag) (t2 M1 1) =
      leftBond ⁅hZ Zdiag, t2 M1 1⁆ + leftBond (t2 Zdiag ⁅Zdiag, M1⁆) := by
    rw [Li, ← leftBond_lie]
    simp only [hZ, leftBond_t2, rightBond_t2, lie_t3_left_right, lie_t3_right_left, lie_one_right,
      t3_zero_mid, add_zero]
  have h2 : Li (hZ Zdiag) (t2 1 M2) =
      leftBond ⁅hZ Zdiag, t2 1 M2⁆ + rightBond (t2 ⁅Zdiag, M2⁆ Zdiag) := by
    rw [Li, ← leftBond_lie]
    simp only [hZ, leftBond_t2, rightBond_t2, lie_t3_left_right, lie_t3_right_left, lie_one_right,
      t3_zero_mid, add_zero]
  rw [Li_add_right, Li_add_right, Li_smul_right, Li_one_right, smul_zero, add_zero, h1, h2]
  simp only [mul_add, Matrix.trace_add, trace_strict3_leftBond hC, trace_strict3_rightBond hA,
    add_zero]

private theorem trace_strict3_Li_hZ_strict {A B C : Site} (_hA : A.trace = 0) (hC : C.trace = 0)
    (S : Bond) :
    (t3 A B C * Li (hZ Zdiag) S).trace =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, S ![p, q] ![r, s] * (
        (A * Zdiag).trace * (zval p - zval r) * (B * Eij p r).trace * (C * Eij q s).trace +
        (A * Eij p r).trace * (zval q - zval s) * (B * Eij q s).trace * (C * Zdiag).trace) := by
  conv_lhs => rw [bond_eq_sum_Eij S]
  simp only [Li_sum_right, Li_smul_right, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Li, ← leftBond_lie, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add,
    trace_strict3_leftBond hC, zero_add]
  simp only [hZ, leftBond_t2, rightBond_t2, lie_t3_left_right, lie_t3_right_left,
    lie_Zdiag_Eij, t3_smul_mid, Matrix.mul_smul, Matrix.trace_smul, t3_mul, trace_t3, smul_eq_mul]
  ring

private theorem sum_trace_Qdiag_Eij (f : Fin 3 → Fin 3 → ℂ) :
    (∑ q : Fin 3, ∑ s : Fin 3, f q s * (Qdiag * Eij q s).trace) =
      f 0 0 - 2 * f 1 1 + f 2 2 := by
  simp [Fin.sum_univ_three, trace_mul_Eij, Qdiag]
  ring

private theorem strict3_kernel_form {c : ℂ} (hc : c ≠ 0) (V : Site)
    {X : Triple} (hX3 : ∀ A B C : Site, A.trace = 0 → C.trace = 0 → (t3 A B C * X).trace = 0)
    {Δ : Bond} (hmem : X + Li (hSym c Zdiag V) Δ ∈ Vtel) :
    ∃ (aZZ aS aA aQQ : ℂ) (M : Site), (∀ i : Fin 3, M i i = 0) ∧
      strict2 Δ = aZZ • t2 Zdiag Zdiag +
        aS • (t2 Zdiag Qdiag + t2 Qdiag Zdiag) +
        aA • (t2 Zdiag Qdiag - t2 Qdiag Zdiag) +
        aQQ • t2 Qdiag Qdiag + (t2 Zdiag M - t2 M Zdiag) := by
  obtain ⟨M1, M2, γ, _, _, hΔ⟩ := bond_decompose Δ
  let S : Bond := strict2 Δ
  have hprobe : ∀ A B C : Site, A.trace = 0 → C.trace = 0 →
      (t3 A B C * Li (hZ Zdiag) S).trace = 0 := fun A B C hA hC => by
    have h0 := trace_strict3_mem_Vtel (B := B) hA hC hmem
    rw [mul_add, Matrix.trace_add, hX3 A B C hA hC, zero_add, hSym, Li_add_left, Li_smul_left,
      mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      trace_strict3_Li_hV hA hC V Δ, add_zero] at h0
    have h1 : (t3 A B C * Li (hZ Zdiag) Δ).trace = 0 := (mul_eq_zero.mp h0).resolve_left hc
    have hΔ' : Δ = S + (t2 M1 1 + t2 1 M2 + γ • 1) := by rw [hΔ]; abel
    rw [hΔ', Li_add_right, mul_add, Matrix.trace_add,
      trace_strict3_Li_hZ_oneSite hA hC M1 M2 γ, add_zero] at h1
    exact h1
  -- Probe 1: A = Zdiag, B = Eij b a (a ≠ b), C traceless orthogonal to Zdiag
  have hR_eval : ∀ (a b : Fin 3) (C : Site), a ≠ b → C.trace = 0 → (C * Zdiag).trace = 0 →
      ∑ q : Fin 3, ∑ s : Fin 3, S ![a, q] ![b, s] * (C * Eij q s).trace = 0 := by
    intro a b C hab hCtr hCZ
    have hp := hprobe Zdiag (Eij b a) C Zdiag_trace hCtr
    rw [trace_strict3_Li_hZ_strict Zdiag_trace hCtr S] at hp
    simp only [hCZ, mul_zero, add_zero, trace_Zdiag_sq, trace_Eij_Eij] at hp
    have hcollapse : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        S ![p, q] ![r, s] * (2 * (zval p - zval r) *
          (if a = p ∧ b = r then 1 else 0) * (C * Eij q s).trace)) =
        2 * (zval a - zval b) * ∑ q : Fin 3, ∑ s : Fin 3, S ![a, q] ![b, s] * (C * Eij q s).trace := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
          simp; ring
        · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hr]
        · simp
      · intro p _ hp
        exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun s _ => by simp [Ne.symm hp]
      · simp
    rw [hcollapse] at hp
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) (zval_sub_ne_zero hab))
  -- Probe 2: A traceless orthogonal to Zdiag, B = Eij b a (a ≠ b), C = Zdiag
  have hL_eval : ∀ (a b : Fin 3) (A : Site), a ≠ b → A.trace = 0 → (A * Zdiag).trace = 0 →
      ∑ p : Fin 3, ∑ r : Fin 3, S ![p, a] ![r, b] * (A * Eij p r).trace = 0 := by
    intro a b A hab hAtr hAZ
    have hp := hprobe A (Eij b a) Zdiag hAtr Zdiag_trace
    rw [trace_strict3_Li_hZ_strict hAtr Zdiag_trace S] at hp
    simp only [hAZ, zero_mul, zero_add, trace_Zdiag_sq, trace_Eij_Eij] at hp
    have hcollapse : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        S ![p, q] ![r, s] * ((A * Eij p r).trace * (zval q - zval s) *
          (if a = q ∧ b = s then 1 else 0) * 2)) =
        2 * (zval a - zval b) * ∑ p : Fin 3, ∑ r : Fin 3, S ![p, a] ![r, b] * (A * Eij p r).trace := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single b]
        · simp; ring
        · intro s _ hs; simp [Ne.symm hs]
        · simp
      · intro q _ hq
        exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by simp [Ne.symm hq]
      · simp
    rw [hcollapse] at hp
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) (zval_sub_ne_zero hab))
  have hboth_off : ∀ a b d e : Fin 3, a ≠ b → d ≠ e → S ![a, d] ![b, e] = 0 := by
    intro a b d e hab hde
    have h := hR_eval a b (Eij e d) hab (trace_Eij_ne (Ne.symm hde)) (trace_Eij_Zdiag hde)
    simp only [trace_Eij_Eij] at h
    rw [Finset.sum_eq_single d, Finset.sum_eq_single e] at h
    · simpa using h
    · intro s _ hs; simp [Ne.symm hs]
    · simp
    · intro q _ hq; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hq]
    · simp
  have hR_diag : ∀ a b q : Fin 3, a ≠ b → S ![a, q] ![b, q] = S ![a, 0] ![b, 0] * zval q := by
    intro a b q hab
    have hQ := hR_eval a b Qdiag hab Qdiag_trace trace_Qdiag_Zdiag
    rw [sum_trace_Qdiag_Eij (fun q s => S ![a, q] ![b, s])] at hQ
    have htr : S ![a, 0] ![b, 0] + S ![a, 1] ![b, 1] + S ![a, 2] ![b, 2] = 0 := by
      have h := congrArg (fun M : Site => M a b) (pt2_strict2 Δ)
      simpa [S, pt2, Fin.sum_univ_three] using h
    match q with
    | 0 => simp [zval]
    | 1 => simp [zval]; linear_combination htr / 3 - hQ / 3
    | 2 => simp [zval]; linear_combination (2 / 3 : ℂ) * htr + (1 / 3 : ℂ) * hQ
  have hL_diag : ∀ a b p : Fin 3, a ≠ b → S ![p, a] ![p, b] = zval p * S ![0, a] ![0, b] := by
    intro a b p hab
    have hQ := hL_eval a b Qdiag hab Qdiag_trace trace_Qdiag_Zdiag
    rw [sum_trace_Qdiag_Eij (fun p r => S ![p, a] ![r, b])] at hQ
    have htr : S ![0, a] ![0, b] + S ![1, a] ![1, b] + S ![2, a] ![2, b] = 0 := by
      have h := congrArg (fun M : Site => M a b) (pt1_strict2 Δ)
      simpa [S, pt1, Fin.sum_univ_three] using h
    match p with
    | 0 => simp [zval]
    | 1 => simp [zval]; linear_combination htr / 3 - hQ / 3
    | 2 => simp [zval]; linear_combination (2 / 3 : ℂ) * htr + (1 / 3 : ℂ) * hQ
  have hanti : ∀ a b : Fin 3, a ≠ b → S ![a, 0] ![b, 0] = -S ![0, a] ![0, b] := by
    intro a b hab
    have hp := hprobe Zdiag (Eij b a) Zdiag Zdiag_trace Zdiag_trace
    rw [trace_strict3_Li_hZ_strict Zdiag_trace Zdiag_trace S] at hp
    simp only [trace_Zdiag_sq, trace_Eij_Eij] at hp
    have hterm : ∀ p r : Fin 3, (Zdiag * Eij p r).trace = if p = r then zval p else 0 := by
      intro p r; rw [trace_mul_Eij]
      by_cases hpr : p = r
      · subst hpr; simp [Zdiag, zval]
      · simp [Zdiag, hpr, Ne.symm hpr]
    simp only [hterm] at hp
    have h1 : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        S ![p, q] ![r, s] *
          (2 * (zval p - zval r) * (if a = p ∧ b = r then 1 else 0) * (if q = s then zval q else 0) +
           (if p = r then zval p else 0) * (zval q - zval s) * (if a = q ∧ b = s then 1 else 0) * 2)) =
        4 * (zval a - zval b) * (S ![a, 0] ![b, 0] + S ![0, a] ![0, b]) := by
      simp only [mul_add, Finset.sum_add_distrib]
      have hA : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          S ![p, q] ![r, s] * (2 * (zval p - zval r) * (if a = p ∧ b = r then 1 else 0) *
            (if q = s then zval q else 0))) =
          4 * (zval a - zval b) * S ![a, 0] ![b, 0] := by
        rw [Finset.sum_eq_single a]
        · rw [Fin.sum_univ_three]
          have hq (q : Fin 3) : (∑ r : Fin 3, ∑ s : Fin 3,
              S ![a, q] ![r, s] * (2 * (zval a - zval r) * (if a = a ∧ b = r then 1 else 0) *
                (if q = s then zval q else 0))) =
              S ![a, q] ![b, q] * (2 * (zval a - zval b) * zval q) := by
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single q]
              · simp
              · intro s _ hs; simp [Ne.symm hs]
              · simp
            · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hr]
            · simp
          rw [hq 0, hq 1, hq 2, hR_diag a b 0 hab, hR_diag a b 1 hab, hR_diag a b 2 hab]
          simp [zval]; ring
        · intro p _ hp
          exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
            Finset.sum_eq_zero fun s _ => by simp [Ne.symm hp]
        · simp
      have hB : (∑ p : Fin 3, ∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          S ![p, q] ![r, s] * ((if p = r then zval p else 0) * (zval q - zval s) *
            (if a = q ∧ b = s then 1 else 0) * 2)) =
          4 * (zval a - zval b) * S ![0, a] ![0, b] := by
        rw [Fin.sum_univ_three]
        have hp_ (p : Fin 3) : (∑ q : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
            S ![p, q] ![r, s] * ((if p = r then zval p else 0) * (zval q - zval s) *
              (if a = q ∧ b = s then 1 else 0) * 2)) =
            S ![p, a] ![p, b] * (zval p * (zval a - zval b) * 2) := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro s _ hs; simp [Ne.symm hs]
              · simp
            · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hr]
            · simp
          · intro q _ hq
            exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by simp [Ne.symm hq]
          · simp
        rw [hp_ 0, hp_ 1, hp_ 2, hL_diag a b 0 hab, hL_diag a b 1 hab, hL_diag a b 2 hab]
        simp [zval]; ring
      rw [hA, hB]
    rw [h1] at hp
    have hsum0 := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) (zval_sub_ne_zero hab))
    linear_combination hsum0
  let D : Fin 3 → Fin 3 → ℂ := fun p q => S ![p, q] ![p, q]
  let aZZ : ℂ := (D 0 0 - D 0 2 - D 2 0 + D 2 2) / 4
  let aZQ : ℂ := (D 0 0 - 2 * D 0 1 + D 0 2 - D 2 0 + 2 * D 2 1 - D 2 2) / 12
  let aQZ : ℂ := (D 0 0 - D 0 2 - 2 * D 1 0 + 2 * D 1 2 + D 2 0 - D 2 2) / 12
  let aQQ : ℂ := (D 0 0 - 2 * D 0 1 + D 0 2 - 2 * D 1 0 + 4 * D 1 1 - 2 * D 1 2 +
      D 2 0 - 2 * D 2 1 + D 2 2) / 36
  let M : Site := Matrix.of fun a b => if a = b then 0 else S ![0, a] ![0, b]
  refine ⟨aZZ, (aZQ + aQZ) / 2, (aZQ - aQZ) / 2, aQQ, M, fun i => by simp [M], ?_⟩
  have hr0 : D 0 0 + D 0 1 + D 0 2 = 0 := by
    have h := congrArg (fun X : Site => X 0 0) (pt2_strict2 Δ)
    simpa [D, S, pt2, Fin.sum_univ_three] using h
  have hr1 : D 1 0 + D 1 1 + D 1 2 = 0 := by
    have h := congrArg (fun X : Site => X 1 1) (pt2_strict2 Δ)
    simpa [D, S, pt2, Fin.sum_univ_three] using h
  have hr2 : D 2 0 + D 2 1 + D 2 2 = 0 := by
    have h := congrArg (fun X : Site => X 2 2) (pt2_strict2 Δ)
    simpa [D, S, pt2, Fin.sum_univ_three] using h
  have hc0 : D 0 0 + D 1 0 + D 2 0 = 0 := by
    have h := congrArg (fun X : Site => X 0 0) (pt1_strict2 Δ)
    simpa [D, S, pt1, Fin.sum_univ_three] using h
  have hc1 : D 0 1 + D 1 1 + D 2 1 = 0 := by
    have h := congrArg (fun X : Site => X 1 1) (pt1_strict2 Δ)
    simpa [D, S, pt1, Fin.sum_univ_three] using h
  have hc2 : D 0 2 + D 1 2 + D 2 2 = 0 := by
    have h := congrArg (fun X : Site => X 2 2) (pt1_strict2 Δ)
    simpa [D, S, pt1, Fin.sum_univ_three] using h
  have hdiag_match : ∀ p q : Fin 3, D p q =
      aZZ * (Zdiag p p * Zdiag q q) +
      ((aZQ + aQZ) / 2) * (Zdiag p p * Qdiag q q + Qdiag p p * Zdiag q q) +
      ((aZQ - aQZ) / 2) * (Zdiag p p * Qdiag q q - Qdiag p p * Zdiag q q) +
      aQQ * (Qdiag p p * Qdiag q q) := by
    intro p q
    match p, q with
    | 0, 0 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr0 + (1 / 3 : ℂ) * hc0 - (1 / 9 : ℂ) * hr1 - (1 / 9 : ℂ) * hr2
    | 0, 1 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr0 + (1 / 3 : ℂ) * hc1 - (1 / 9 : ℂ) * hr1 - (1 / 9 : ℂ) * hr2
    | 0, 2 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr0 + (1 / 3 : ℂ) * hc2 - (1 / 9 : ℂ) * hr1 - (1 / 9 : ℂ) * hr2
    | 1, 0 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr1 + (1 / 3 : ℂ) * hc0 - (1 / 9 : ℂ) * hr0 - (1 / 9 : ℂ) * hr2
    | 1, 1 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr1 + (1 / 3 : ℂ) * hc1 - (1 / 9 : ℂ) * hr0 - (1 / 9 : ℂ) * hr2
    | 1, 2 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr1 + (1 / 3 : ℂ) * hc2 - (1 / 9 : ℂ) * hr0 - (1 / 9 : ℂ) * hr2
    | 2, 0 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr2 + (1 / 3 : ℂ) * hc0 - (1 / 9 : ℂ) * hr0 - (1 / 9 : ℂ) * hr1
    | 2, 1 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr2 + (1 / 3 : ℂ) * hc1 - (1 / 9 : ℂ) * hr0 - (1 / 9 : ℂ) * hr1
    | 2, 2 => simp [Zdiag, Qdiag, aZZ, aZQ, aQZ, aQQ]; linear_combination (2 / 9 : ℂ) * hr2 + (1 / 3 : ℂ) * hc2 - (1 / 9 : ℂ) * hr0 - (1 / 9 : ℂ) * hr1
  ext s t
  have hs : s = ![s 0, s 1] := funext fun i => by fin_cases i <;> rfl
  have ht : t = ![t 0, t 1] := funext fun i => by fin_cases i <;> rfl
  change S s t = _
  rw [hs, ht]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, t2,
    Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1
  · rw [h0, h1]
    simp only [M, Matrix.of_apply, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]
    exact hdiag_match (t 0) (t 1)
  · rw [h0]
    have hdiag0 : Zdiag (s 1) (t 1) = 0 := Matrix.diagonal_apply_ne _ h1
    have hqdiag0 : Qdiag (s 1) (t 1) = 0 := Matrix.diagonal_apply_ne _ h1
    simp only [hdiag0, hqdiag0, M, Matrix.of_apply, ↓reduceIte, h1, mul_zero,
      add_zero, zero_add, sub_zero]
    rw [hL_diag (s 1) (t 1) (t 0) h1]
    simp [Zdiag, zval]
  · rw [h1]
    have hdiag0 : Zdiag (s 0) (t 0) = 0 := Matrix.diagonal_apply_ne _ h0
    have hqdiag0 : Qdiag (s 0) (t 0) = 0 := Matrix.diagonal_apply_ne _ h0
    simp only [hdiag0, hqdiag0, M, Matrix.of_apply, ↓reduceIte, h0, mul_zero, zero_mul,
      add_zero, zero_add, zero_sub]
    rw [hR_diag (s 0) (t 0) (t 1) h0, hanti (s 0) (t 0) h0]
    simp [Zdiag, zval]
  · have hz0 : Zdiag (s 0) (t 0) = 0 := Matrix.diagonal_apply_ne _ h0
    have hq0 : Qdiag (s 0) (t 0) = 0 := Matrix.diagonal_apply_ne _ h0
    have hz1 : Zdiag (s 1) (t 1) = 0 := Matrix.diagonal_apply_ne _ h1
    have hq1 : Qdiag (s 1) (t 1) = 0 := Matrix.diagonal_apply_ne _ h1
    rw [hboth_off (s 0) (t 0) (s 1) (t 1) h0 h1]
    simp [hz0, hq0, hz1, hq1]

/-! ### Step 4: Classification of `ker(Li (hSym c Zdiag V) mod Vtel)` -/

private theorem ker_Li_hSym {c : ℂ} (hc : c ≠ 0) {V : Site} (hVH : V.IsHermitian)
    (hVtr : V.trace = 0)
    (hconn : (V 0 1 ≠ 0 ∨ V 0 2 ≠ 0) ∧ (V 0 1 ≠ 0 ∨ V 1 2 ≠ 0) ∧ (V 0 2 ≠ 0 ∨ V 1 2 ≠ 0))
    {Δ : Bond} (hmem : Li (hSym c Zdiag V) Δ ∈ Vtel) :
    ∃ (β γ : ℂ) (B : Site), Δ = β • hSym c Zdiag V + hGauge B + γ • 1 := by
  have hmem0 : (0 : Triple) + Li (hSym c Zdiag V) Δ ∈ Vtel := by simpa using hmem
  obtain ⟨aZZ, aS, aA, aQQ, M, hMdiag, hS⟩ :=
    strict3_kernel_form hc V (fun _ _ _ _ _ => by simp) hmem0
  obtain ⟨M1, M2, γ, hM1tr, hM2tr, hΔdec⟩ := bond_decompose Δ
  have hMtr : M.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, hMdiag]
  let N0 : Site := M1 + M2
  let B0 : Site := (1 / 2 : ℂ) • (M1 - M2)
  have hΔ_split : Δ = strict2 Δ + hV N0 + hGauge B0 + γ • 1 := by
    conv_lhs => rw [hΔdec]
    simp only [hV, hGauge, N0, B0, t2_add_left, t2_add_right, t2_sub_left, t2_sub_right,
      t2_smul_left, t2_smul_right, smul_add, smul_sub]
    module
  have hLi_gauge_r : Li (hSym c Zdiag V) (hGauge B0) ∈ Vtel := by
    have h0 : Li (hSym c Zdiag V) (hGauge B0) = -Li (hGauge B0) (hSym c Zdiag V) := by
      simp only [Li]
      have hskew (X Y : Triple) : ⁅X, Y⁆ = -⁅Y, X⁆ := by simp only [Ring.lie_def, neg_sub]
      rw [hskew (leftBond (hSym c Zdiag V)) (leftBond (hGauge B0)),
          hskew (leftBond (hSym c Zdiag V)) (rightBond (hGauge B0)),
          hskew (rightBond (hSym c Zdiag V)) (leftBond (hGauge B0))]
      abel
    rw [h0]
    exact Vtel.neg_mem (Li_gauge_mem_Vtel B0 _)
  have hmem1 : Li (hSym c Zdiag V) (strict2 Δ + hV N0) ∈ Vtel := by
    have h1 := Vtel.sub_mem hmem hLi_gauge_r
    rw [hΔ_split, Li_add_right, Li_add_right, Li_add_right, Li_smul_right, Li_one_right,
      smul_zero, add_zero, add_sub_cancel_right] at h1
    simpa only [← Li_add_right] using h1
  have hpair_eval : ∀ A B : Site, A.trace = 0 → B.trace = 0 →
      (pairSum A B * Li (hSym c Zdiag V) (strict2 Δ + hV N0)).trace = 0 := fun A B hA hB =>
    trace_pairSum_mem_Vtel hA hB hmem1
  have hZ_comm_diag : ∀ P Q : Site,
      (P = Zdiag ∨ P = Qdiag) → (Q = Zdiag ∨ Q = Qdiag) → ⁅t2 Zdiag Zdiag, t2 P Q⁆ = 0 := by
    intro P Q hP hQ
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
      simp [Ring.lie_def, t2_mul, Zdiag_mul_Qdiag_comm]
  have hZ_comm_anti : ⁅t2 Zdiag Zdiag, t2 Zdiag M - t2 M Zdiag⁆ =
      t2 (Zdiag * Zdiag) ⁅Zdiag, M⁆ - t2 ⁅Zdiag, M⁆ (Zdiag * Zdiag) := by
    simp only [Ring.lie_def, t2_mul, mul_sub, sub_mul, t2_sub_left, t2_sub_right]
    abel
  have hpair_formula : ∀ A B : Site, A.trace = 0 → B.trace = 0 →
      3 * c * (t2 A B * (t2 (Zdiag * Zdiag) ⁅Zdiag, M⁆ - t2 ⁅Zdiag, M⁆ (Zdiag * Zdiag))).trace +
      3 * (t2 A B * (
        aZZ • (t2 ⁅V, Zdiag⁆ Zdiag + t2 Zdiag ⁅V, Zdiag⁆) +
        aS • ((t2 ⁅V, Zdiag⁆ Qdiag + t2 Zdiag ⁅V, Qdiag⁆) +
              (t2 ⁅V, Qdiag⁆ Zdiag + t2 Qdiag ⁅V, Zdiag⁆)) +
        aA • ((t2 ⁅V, Zdiag⁆ Qdiag + t2 Zdiag ⁅V, Qdiag⁆) -
              (t2 ⁅V, Qdiag⁆ Zdiag + t2 Qdiag ⁅V, Zdiag⁆)) +
        aQQ • (t2 ⁅V, Qdiag⁆ Qdiag + t2 Qdiag ⁅V, Qdiag⁆) +
        ((t2 ⁅V, Zdiag⁆ M + t2 Zdiag ⁅V, M⁆) - (t2 ⁅V, M⁆ Zdiag + t2 M ⁅V, Zdiag⁆)))).trace +
      3 * c * (t2 A B * (t2 ⁅Zdiag, N0⁆ Zdiag + t2 Zdiag ⁅Zdiag, N0⁆)).trace = 0 := by
    intro A B hA hB
    have h0 := hpair_eval A B hA hB
    rw [hS, Li_add_right, mul_add, Matrix.trace_add, trace_pairSum_Li_hSym_hV hA hB c V N0] at h0
    simp only [Li_add_right, Li_sub_right, Li_smul_right, mul_add, mul_sub, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      trace_pairSum_Li_hSym_t2 hA hB Zdiag_trace Zdiag_trace,
      trace_pairSum_Li_hSym_t2 hA hB Zdiag_trace Qdiag_trace,
      trace_pairSum_Li_hSym_t2 hA hB Qdiag_trace Zdiag_trace,
      trace_pairSum_Li_hSym_t2 hA hB Qdiag_trace Qdiag_trace,
      trace_pairSum_Li_hSym_t2 hA hB Zdiag_trace hMtr,
      trace_pairSum_Li_hSym_t2 hA hB hMtr Zdiag_trace] at h0
    rw [hZ_comm_diag Zdiag Zdiag (Or.inl rfl) (Or.inl rfl),
        hZ_comm_diag Zdiag Qdiag (Or.inl rfl) (Or.inr rfl),
        hZ_comm_diag Qdiag Zdiag (Or.inr rfl) (Or.inl rfl),
        hZ_comm_diag Qdiag Qdiag (Or.inr rfl) (Or.inr rfl)] at h0
    have hZA : (t2 A B * ⁅t2 Zdiag Zdiag, t2 Zdiag M⁆).trace -
        (t2 A B * ⁅t2 Zdiag Zdiag, t2 M Zdiag⁆).trace =
        (t2 A B * (t2 (Zdiag * Zdiag) ⁅Zdiag, M⁆ - t2 ⁅Zdiag, M⁆ (Zdiag * Zdiag))).trace := by
      rw [← Matrix.trace_sub, ← mul_sub, ← lie_sub_right, hZ_comm_anti]
    simp only [mul_sub, Matrix.trace_sub] at hZA
    simp only [mul_add, mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, mul_zero, Matrix.trace_zero] at h0 ⊢
    linear_combination h0 - 3 * c * hZA
  have hVZ : ∀ a b : Fin 3, (Eij b a * ⁅V, Zdiag⁆).trace = (zval b - zval a) * V a b := by
    intro a b
    rw [trace_Eij_mul]; simp [Ring.lie_def, Zdiag, zval, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hVQ : ∀ a b : Fin 3, (Eij b a * ⁅V, Qdiag⁆).trace = (qval b - qval a) * V a b := by
    intro a b
    rw [trace_Eij_mul]; simp [Ring.lie_def, Qdiag, qval, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hoff_eq : ∀ a1 b1 a2 b2 : Fin 3, a1 ≠ b1 → a2 ≠ b2 →
      (zval b1 - zval a1) * V a1 b1 * M a2 b2 - M a1 b1 * ((zval b2 - zval a2) * V a2 b2) = 0 := by
    intro a1 b1 a2 b2 h1 h2
    have hp := hpair_formula (Eij b1 a1) (Eij b2 a2) (trace_Eij_ne (Ne.symm h1))
      (trace_Eij_ne (Ne.symm h2))
    simp only [mul_add, mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, t2_mul, trace_t2,
      trace_Eij_Zdiag h1, trace_Eij_Zdiag h2, trace_Eij_Qdiag h1, trace_Eij_Qdiag h2,
      trace_Eij_Zsq h1, trace_Eij_Zsq h2, hVZ, trace_Eij_mul,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hp
    linear_combination hp / 3
  have hex_v : ∃ a0 b0 : Fin 3, a0 ≠ b0 ∧ V a0 b0 ≠ 0 := by
    rcases hconn.1 with h01 | h02
    · exact ⟨0, 1, by decide, h01⟩
    · exact ⟨0, 2, by decide, h02⟩
  obtain ⟨a0, b0, hab0, hv0⟩ := hex_v
  have hz0 : zval a0 - zval b0 ≠ 0 := zval_sub_ne_zero hab0
  let α : ℂ := M a0 b0 / ((zval a0 - zval b0) * V a0 b0)
  have hM_prop : ∀ a b : Fin 3, a ≠ b → M a b = α * ((zval a - zval b) * V a b) := by
    intro a b hab
    have h := hoff_eq a0 b0 a b hab0 hab
    have hden : (zval a0 - zval b0) * V a0 b0 ≠ 0 := mul_ne_zero hz0 hv0
    dsimp only [α]
    apply mul_left_cancel₀ hden
    rw [← mul_assoc, mul_div_cancel₀ _ hden]
    linear_combination -h
  have hQ_VZ : (Qdiag * ⁅V, Zdiag⁆).trace = 0 := by
    rw [Ring.lie_def, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc Qdiag V Zdiag,
      Matrix.trace_mul_comm (Qdiag * V) Zdiag, ← Matrix.mul_assoc, Zdiag_mul_Qdiag_comm,
      Matrix.mul_assoc, sub_self]
  have hQ_VQ : (Qdiag * ⁅V, Qdiag⁆).trace = 0 := by
    rw [Ring.lie_def, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc Qdiag V Qdiag,
      Matrix.trace_mul_comm (Qdiag * V) Qdiag, sub_self]
  have hQ_ZM : (Qdiag * ⁅Zdiag, M⁆).trace = 0 := by
    rw [Ring.lie_def, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc Qdiag Zdiag M,
      ← Zdiag_mul_Qdiag_comm, Matrix.mul_assoc, Matrix.trace_mul_comm Zdiag,
      ← Matrix.mul_assoc, sub_self]
  have hQ_M : (Qdiag * M).trace = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Qdiag, Fin.sum_univ_three, hMdiag]
  have hasymQ : ∀ a b : Fin 3, a ≠ b →
      (36 * (zval a - zval b) * aA + 12 * c * (zval a - zval b) ^ 2 * α) * V a b = 0 := by
    intro a b hab
    have hp1 := hpair_formula Qdiag (Eij b a) Qdiag_trace (trace_Eij_ne (Ne.symm hab))
    have hp2 := hpair_formula (Eij b a) Qdiag (trace_Eij_ne (Ne.symm hab)) Qdiag_trace
    have hZM_ab : (Eij b a * ⁅Zdiag, M⁆).trace = (zval a - zval b) * M a b := by
      rw [trace_Eij_mul]; simp [Ring.lie_def, Zdiag, zval, Matrix.mul_diagonal, Matrix.diagonal_mul]
      ring
    simp only [mul_add, mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, t2_mul, trace_t2,
      trace_Qdiag_Zdiag, trace_Qdiag_sq, trace_Qdiag_Zsq,
      trace_Eij_Zdiag hab, trace_Eij_Qdiag hab, trace_Eij_Zsq hab,
      hQ_ZM, hQ_VZ, hQ_VQ, hQ_M, hVZ, hVQ, hZM_ab,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] at hp1 hp2
    have hdiff : 36 * (zval a - zval b) * V a b * aA + 12 * c * (zval a - zval b) * M a b = 0 := by
      linear_combination hp1 - hp2
    rw [hM_prop a b hab] at hdiff
    linear_combination hdiff
  have hv0_sym : V b0 a0 ≠ 0 := by
    have h := congrArg (fun X : Site => X b0 a0) hVH.eq.symm
    simp only [Matrix.conjTranspose_apply] at h
    rw [h]; exact star_ne_zero.mpr hv0
  have heq1 := (mul_eq_zero.mp (hasymQ a0 b0 hab0)).resolve_right hv0
  have heq2 := (mul_eq_zero.mp (hasymQ b0 a0 (Ne.symm hab0))).resolve_right hv0_sym
  have hα0 : α = 0 := by
    have hsum : 24 * c * (zval a0 - zval b0) ^ 2 * α = 0 := by linear_combination heq1 + heq2
    have hnz : 24 * c * (zval a0 - zval b0) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 hz0)
    exact (mul_eq_zero.mp hsum).resolve_left hnz
  have haA0 : aA = 0 := by
    have hdiff : 72 * (zval a0 - zval b0) * aA = 0 := by linear_combination heq1 - heq2
    have hnz : 72 * (zval a0 - zval b0) ≠ 0 := mul_ne_zero (by norm_num) hz0
    exact (mul_eq_zero.mp hdiff).resolve_left hnz
  have hM0 : M = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hMdiag i
    · rw [hM_prop i j hij, hα0, zero_mul]; rfl
  have hsymQ : ∀ a b : Fin 3, a ≠ b →
      ((zval b - zval a) * aS + (qval b - qval a) * aQQ) * V a b = 0 := by
    intro a b hab
    have hp1 := hpair_formula Qdiag (Eij b a) Qdiag_trace (trace_Eij_ne (Ne.symm hab))
    have hp2 := hpair_formula (Eij b a) Qdiag (trace_Eij_ne (Ne.symm hab)) Qdiag_trace
    simp only [hM0, haA0, lie_zero_right, t2_mul, trace_t2, mul_add, mul_sub, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      trace_Qdiag_Zdiag, trace_Qdiag_sq,
      trace_Eij_Zdiag hab, trace_Eij_Qdiag hab,
      hQ_VZ, hQ_VQ, hVZ, hVQ,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, Matrix.trace_zero] at hp1 hp2
    linear_combination (hp1 + hp2) / 36
  have haS_aQQ : aS = 0 ∧ aQQ = 0 := by
    have e01 : V 0 1 ≠ 0 → (-aS - 3 * aQQ = 0) := fun h => by
      have h0 := (mul_eq_zero.mp (hsymQ 0 1 (by decide))).resolve_right h
      norm_num [zval, qval] at h0; linear_combination h0
    have e12 : V 1 2 ≠ 0 → (-aS + 3 * aQQ = 0) := fun h => by
      have h0 := (mul_eq_zero.mp (hsymQ 1 2 (by decide))).resolve_right h
      norm_num [zval, qval] at h0; linear_combination h0
    have e02 : V 0 2 ≠ 0 → (-2 * aS = 0) := fun h => by
      have h0 := (mul_eq_zero.mp (hsymQ 0 2 (by decide))).resolve_right h
      norm_num [zval, qval] at h0; rw [h0, mul_zero]
    rcases hconn with ⟨h1, h2, h3⟩
    rcases h1 with h01 | h02
    · rcases h3 with h02' | h12'
      · have hA := e01 h01; have hB := e02 h02'
        exact ⟨by linear_combination -hB / 2, by linear_combination hB / 6 - hA / 3⟩
      · have hA := e01 h01; have hB := e12 h12'
        exact ⟨by linear_combination -hA / 2 - hB / 2, by linear_combination hB / 6 - hA / 6⟩
    · rcases h2 with h01' | h12'
      · have hA := e01 h01'; have hB := e02 h02
        exact ⟨by linear_combination -hB / 2, by linear_combination hB / 6 - hA / 3⟩
      · have hA := e02 h02; have hB := e12 h12'
        exact ⟨by linear_combination -hA / 2, by linear_combination hB / 3 - hA / 6⟩
  let β : ℂ := aZZ / c
  let N : Site := N0 - β • V
  have hS_eq : strict2 Δ = (β * c) • t2 Zdiag Zdiag := by
    rw [hS, haS_aQQ.1, haS_aQQ.2, haA0, hM0]
    have hβc : β * c = aZZ := div_mul_cancel₀ aZZ hc
    rw [hβc]
    have ht0 : t2 Zdiag (0 : Site) = 0 := by ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two]
    have ht1 : t2 (0 : Site) Zdiag = 0 := by ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two]
    simp only [zero_smul, add_zero, ht0, ht1, sub_self]
  have hLi_self : Li (hSym c Zdiag V) (hSym c Zdiag V) = 0 := by
    simp only [Li, lie_self_zero, zero_add]
    have hskew : ⁅rightBond (hSym c Zdiag V), leftBond (hSym c Zdiag V)⁆ =
        -⁅leftBond (hSym c Zdiag V), rightBond (hSym c Zdiag V)⁆ := by simp only [Ring.lie_def, neg_sub]
    rw [hskew, add_neg_cancel]
  have hN_mem : Li (hSym c Zdiag V) (hV N) ∈ Vtel := by
    have heq : strict2 Δ + hV N0 = β • hSym c Zdiag V + hV N := by
      rw [hS_eq]
      simp only [hSym, hZ, hV, N, t2_sub_left, t2_sub_right, t2_smul_left, t2_smul_right,
        smul_add, smul_sub, smul_smul]
      module
    rw [heq, Li_add_right, Li_smul_right, hLi_self, smul_zero, zero_add] at hmem1
    exact hmem1
  have hN_diag : ∀ a b : Fin 3, a ≠ b → N a b = 0 := by
    intro a b hab
    have h0 := trace_pairSum_mem_Vtel Zdiag_trace (trace_Eij_ne (Ne.symm hab)) hN_mem
    rw [trace_pairSum_Li_hSym_hV Zdiag_trace (trace_Eij_ne (Ne.symm hab)) c V N] at h0
    have hZN_ab : (Eij b a * ⁅Zdiag, N⁆).trace = (zval a - zval b) * N a b := by
      rw [trace_Eij_mul]; simp [Ring.lie_def, Zdiag, zval, Matrix.mul_diagonal, Matrix.diagonal_mul]
      ring
    simp only [mul_add, Matrix.trace_add, t2_mul, trace_t2, trace_Zdiag_sq,
      trace_Eij_Zdiag hab, mul_zero, zero_add, hZN_ab] at h0
    have hnz : 3 * c * (2 * (zval a - zval b)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc) (mul_ne_zero (by norm_num) (zval_sub_ne_zero hab))
    have h0' : 3 * c * (2 * (zval a - zval b)) * N a b = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h0').resolve_left hnz
  have hN_const_edge : ∀ a b : Fin 3, a ≠ b → V a b ≠ 0 → N a a = N b b := by
    intro a b hab hvab
    have h0 := trace_singleSum_mem_Vtel (Eij b a) hN_mem
    have hZ_comm_N : ⁅Zdiag, N⁆ = 0 := by
      ext i j
      simp only [Ring.lie_def, Matrix.sub_apply, Zdiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij; ring
      · rw [hN_diag i j hij]; ring
    have hLiZ0 : Li (hZ Zdiag) (hV N) = 0 := by
      have hL : ⁅t3 Zdiag Zdiag 1, t3 N 1 1⁆ = 0 := by
        simp only [Ring.lie_def, t3_mul, mul_one, one_mul]
        have hcomm : Zdiag * N = N * Zdiag := sub_eq_zero.mp hZ_comm_N
        simp [hcomm]
      simp only [Li, hZ, hV, leftBond_smul, rightBond_smul, leftBond_add, rightBond_add,
        leftBond_t2, rightBond_t2, lie_smul_right, lie_add_right, lie_t3_left_right,
        lie_t3_right_left, lie_one_right, hZ_comm_N, hL, t3_zero_mid, add_zero, smul_zero]
    have hLiV : Li (hV V) (hV N) =
        (1 / 4 : ℂ) • (t3 ⁅V, N⁆ 1 1 + (3 : ℂ) • t3 1 ⁅V, N⁆ 1) := by
      have hL : ⁅t3 V 1 1, t3 N 1 1⁆ = t3 ⁅V, N⁆ 1 1 := by
        simp only [Ring.lie_def, t3_mul, mul_one, t3_sub_left]
      simp only [Li, hV, leftBond_smul, rightBond_smul, leftBond_add, rightBond_add,
        leftBond_t2, rightBond_t2, lie_smul_left, lie_smul_right, lie_add_left, lie_add_right,
        lie_t3_left_right, lie_t3_right_left, lie_one_left, lie_one_right, t3_zero_mid,
        smul_zero, add_zero, zero_add, hL]
      module
    rw [hSym, Li_add_left, Li_smul_left, hLiZ0, smul_zero, zero_add, hLiV] at h0
    simp only [singleSum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, add_mul, mul_add,
      Matrix.trace_add, t3_mul, trace_t3, mul_one, one_mul, Matrix.trace_one, Fintype.card_fin,
      trace_Eij_ne (Ne.symm hab), mul_zero, zero_mul, add_zero, zero_add, trace_Eij_mul] at h0
    have hVN_ab : ⁅V, N⁆ a b = (N b b - N a a) * V a b := by
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
      · ring
      · intro k _ hk; rw [hN_diag a k (Ne.symm hk), zero_mul]
      · simp
      · intro k _ hk; rw [hN_diag k b hk, mul_zero]
      · simp
    rw [hVN_ab] at h0
    have h1 : 9 * ((N b b - N a a) * V a b) = 0 := by linear_combination h0
    have h2 : N b b - N a a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).resolve_right hvab
    linear_combination -h2
  have hN_eq : N 0 0 = N 1 1 ∧ N 1 1 = N 2 2 := by
    rcases hconn with ⟨h1, h2, h3⟩
    rcases h1 with h01 | h02
    · rcases h3 with h02' | h12'
      · have a := hN_const_edge 0 1 (by decide) h01
        have b := hN_const_edge 0 2 (by decide) h02'
        exact ⟨a, a.symm.trans b⟩
      · exact ⟨hN_const_edge 0 1 (by decide) h01, hN_const_edge 1 2 (by decide) h12'⟩
    · rcases h2 with h01' | h12'
      · have a := hN_const_edge 0 1 (by decide) h01'
        have b := hN_const_edge 0 2 (by decide) h02
        exact ⟨a, a.symm.trans b⟩
      · have a := hN_const_edge 0 2 (by decide) h02
        have b := hN_const_edge 1 2 (by decide) h12'
        exact ⟨a.trans b.symm, b⟩
  have hNtr : N.trace = 0 := by
    simp only [N, N0, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hM1tr, hM2tr, hVtr, add_zero, mul_zero, sub_self]
  have hN0 : N = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have htr : N 0 0 + N 1 1 + N 2 2 = 0 := by
        simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hNtr
      simp only [Matrix.zero_apply]
      match i with
      | 0 => linear_combination htr / 3 + (2 / 3 : ℂ) * hN_eq.1 + hN_eq.2 / 3
      | 1 => linear_combination htr / 3 - hN_eq.1 / 3 + hN_eq.2 / 3
      | 2 => linear_combination htr / 3 - hN_eq.1 / 3 - (2 / 3 : ℂ) * hN_eq.2
    · exact hN_diag i j hij
  refine ⟨β, γ, B0, ?_⟩
  rw [hΔ_split, hS_eq]
  have hN0_eq : N0 = β • V := sub_eq_zero.mp hN0
  rw [hN0_eq]
  simp only [hSym, hZ, hV, t2_smul_left, t2_smul_right, smul_add, smul_smul]
  module

/-! ### Step 6: Contradiction from `leftBond (XY c Zdiag V) + Li (hSym c Zdiag V) R ∈ Vtel` -/

private theorem contradiction_of_XY_add_Li_mem_Vtel {c : ℂ} (hc : c ≠ 0) {V : Site}
    (hVH : V.IsHermitian)
    (hconn : (V 0 1 ≠ 0 ∨ V 0 2 ≠ 0) ∧ (V 0 1 ≠ 0 ∨ V 1 2 ≠ 0) ∧ (V 0 2 ≠ 0 ∨ V 1 2 ≠ 0))
    {R : Bond} (hmem : leftBond (XY c Zdiag V) + Li (hSym c Zdiag V) R ∈ Vtel) : False := by
  have hX3 : ∀ A B C : Site, A.trace = 0 → C.trace = 0 →
      (t3 A B C * leftBond (XY c Zdiag V)).trace = 0 :=
    fun _ _ _ _ hC => trace_strict3_leftBond hC _
  obtain ⟨aZZ, aS, aA, aQQ, M, hMdiag, hS⟩ := strict3_kernel_form hc V hX3 hmem
  obtain ⟨M1, M2, γ, _, _, hRdec⟩ := bond_decompose R
  have hMtr : M.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, hMdiag]
  let N0 : Site := M1 + M2
  let B0 : Site := (1 / 2 : ℂ) • (M1 - M2)
  have hR_split : R = strict2 R + hV N0 + hGauge B0 + γ • 1 := by
    conv_lhs => rw [hRdec]
    simp only [hV, hGauge, N0, B0, t2_add_left, t2_add_right, t2_sub_left, t2_sub_right,
      t2_smul_left, t2_smul_right, smul_add, smul_sub]
    module
  have hLi_gauge_r : Li (hSym c Zdiag V) (hGauge B0) ∈ Vtel := by
    have h0 : Li (hSym c Zdiag V) (hGauge B0) = -Li (hGauge B0) (hSym c Zdiag V) := by
      simp only [Li]
      have hskew (X Y : Triple) : ⁅X, Y⁆ = -⁅Y, X⁆ := by simp only [Ring.lie_def, neg_sub]
      rw [hskew (leftBond (hSym c Zdiag V)) (leftBond (hGauge B0)),
          hskew (leftBond (hSym c Zdiag V)) (rightBond (hGauge B0)),
          hskew (rightBond (hSym c Zdiag V)) (leftBond (hGauge B0))]
      abel
    rw [h0]
    exact Vtel.neg_mem (Li_gauge_mem_Vtel B0 _)
  have hmem1 : leftBond (XY c Zdiag V) + Li (hSym c Zdiag V) (strict2 R + hV N0) ∈ Vtel := by
    have h1 := Vtel.sub_mem hmem hLi_gauge_r
    rw [hR_split, Li_add_right, Li_add_right, Li_add_right, Li_smul_right, Li_one_right,
      smul_zero, add_zero] at h1
    convert h1 using 1
    rw [Li_add_right]; abel
  have hZ_comm_diag : ∀ P Q : Site,
      (P = Zdiag ∨ P = Qdiag) → (Q = Zdiag ∨ Q = Qdiag) → ⁅t2 Zdiag Zdiag, t2 P Q⁆ = 0 := by
    intro P Q hP hQ
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
      simp [Ring.lie_def, t2_mul, Zdiag_mul_Qdiag_comm]
  have hZ_comm_anti : ⁅t2 Zdiag Zdiag, t2 Zdiag M - t2 M Zdiag⁆ =
      t2 (Zdiag * Zdiag) ⁅Zdiag, M⁆ - t2 ⁅Zdiag, M⁆ (Zdiag * Zdiag) := by
    simp only [Ring.lie_def, t2_mul, mul_sub, sub_mul, t2_sub_left, t2_sub_right]
    abel
  have hXY_entry : ∀ a1 b1 a2 b2 : Fin 3, a1 ≠ b1 → a2 ≠ b2 →
      XYoff c Zdiag V ![a1, a2] ![b1, b2] = 0 := by
    intro a1 b1 a2 b2 h1 h2
    have hA1 : (Eij b1 a1).trace = 0 := trace_Eij_ne (Ne.symm h1)
    have hA2 : (Eij b2 a2).trace = 0 := trace_Eij_ne (Ne.symm h2)
    have h0 := trace_symPairSum_mem_Vtel hA1 hA2 hmem1
    rw [mul_add, Matrix.trace_add] at h0
    have hLi_zero : (symPairSum (Eij b1 a1) (Eij b2 a2) *
        Li (hSym c Zdiag V) (strict2 R + hV N0)).trace = 0 := by
      have hp (A B : Site) (hA : A.trace = 0) (hB : B.trace = 0)
          (hAZ : (A * Zdiag).trace = 0) (hBZ : (B * Zdiag).trace = 0)
          (hAQ : (A * Qdiag).trace = 0) (hBQ : (B * Qdiag).trace = 0)
          (hAZ2 : (A * (Zdiag * Zdiag)).trace = 0) (hBZ2 : (B * (Zdiag * Zdiag)).trace = 0) :
          (pairSum A B * Li (hSym c Zdiag V) (strict2 R + hV N0)).trace =
            3 * ((A * ⁅V, Zdiag⁆).trace * (B * M).trace - (A * M).trace * (B * ⁅V, Zdiag⁆).trace) := by
        rw [hS, Li_add_right, mul_add, Matrix.trace_add, trace_pairSum_Li_hSym_hV hA hB c V N0]
        simp only [Li_add_right, Li_sub_right, Li_smul_right, mul_add, mul_sub, Matrix.mul_smul,
          Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
          trace_pairSum_Li_hSym_t2 hA hB Zdiag_trace Zdiag_trace,
          trace_pairSum_Li_hSym_t2 hA hB Zdiag_trace Qdiag_trace,
          trace_pairSum_Li_hSym_t2 hA hB Qdiag_trace Zdiag_trace,
          trace_pairSum_Li_hSym_t2 hA hB Qdiag_trace Qdiag_trace,
          trace_pairSum_Li_hSym_t2 hA hB Zdiag_trace hMtr,
          trace_pairSum_Li_hSym_t2 hA hB hMtr Zdiag_trace]
        rw [hZ_comm_diag Zdiag Zdiag (Or.inl rfl) (Or.inl rfl),
            hZ_comm_diag Zdiag Qdiag (Or.inl rfl) (Or.inr rfl),
            hZ_comm_diag Qdiag Zdiag (Or.inr rfl) (Or.inl rfl),
            hZ_comm_diag Qdiag Qdiag (Or.inr rfl) (Or.inr rfl)]
        have hZA : (t2 A B * ⁅t2 Zdiag Zdiag, t2 Zdiag M⁆).trace -
            (t2 A B * ⁅t2 Zdiag Zdiag, t2 M Zdiag⁆).trace = 0 := by
          rw [← Matrix.trace_sub, ← mul_sub, ← lie_sub_right, hZ_comm_anti]
          simp only [mul_sub, Matrix.trace_sub, t2_mul, trace_t2, hAZ2, hBZ2, mul_zero, zero_mul, sub_self]
        simp only [t2_mul, trace_t2, hAZ, hBZ, hAQ, hBQ,
          mul_zero, zero_mul, add_zero, zero_add, sub_zero, Matrix.trace_zero]
        linear_combination 3 * c * hZA
      rw [symPairSum, add_mul, Matrix.trace_add,
        hp (Eij b1 a1) (Eij b2 a2) hA1 hA2 (trace_Eij_Zdiag h1) (trace_Eij_Zdiag h2)
          (trace_Eij_Qdiag h1) (trace_Eij_Qdiag h2) (trace_Eij_Zsq h1) (trace_Eij_Zsq h2),
        hp (Eij b2 a2) (Eij b1 a1) hA2 hA1 (trace_Eij_Zdiag h2) (trace_Eij_Zdiag h1)
          (trace_Eij_Qdiag h2) (trace_Eij_Qdiag h1) (trace_Eij_Zsq h2) (trace_Eij_Zsq h1)]
      ring
    rw [hLi_zero, add_zero] at h0
    rw [symPairSum, add_mul, Matrix.trace_add, trace_pairSum_leftBond hA2,
      trace_pairSum_leftBond hA1, XY, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add] at h0
    have hdiag0 (A B : Site) (hAZ : (A * Zdiag).trace = 0) (hBZ : (B * Zdiag).trace = 0)
        (hAZ2 : (A * (Zdiag * Zdiag)).trace = 0) (hBZ2 : (B * (Zdiag * Zdiag)).trace = 0)
        (hAZ3 : (A * (Zdiag * Zdiag * Zdiag)).trace = 0)
        (hBZ3 : (B * (Zdiag * Zdiag * Zdiag)).trace = 0) :
        (t2 A B * XYdiag c Zdiag V).trace = 0 := by
      simp only [XYdiag, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, t2_mul,
        trace_t2, hAZ, hBZ, hAZ2, hBZ2, hAZ3, hBZ3, mul_zero, zero_mul, add_zero, smul_zero]
    rw [hdiag0 (Eij b1 a1) (Eij b2 a2) (trace_Eij_Zdiag h1) (trace_Eij_Zdiag h2)
          (trace_Eij_Zsq h1) (trace_Eij_Zsq h2) (trace_Eij_Zcube h1) (trace_Eij_Zcube h2),
        hdiag0 (Eij b2 a2) (Eij b1 a1) (trace_Eij_Zdiag h2) (trace_Eij_Zdiag h1)
          (trace_Eij_Zsq h2) (trace_Eij_Zsq h1) (trace_Eij_Zcube h2) (trace_Eij_Zcube h1),
        add_zero, add_zero, trace_t2_Eij_mul, trace_t2_Eij_mul] at h0
    have hsym_XYoff : XYoff c Zdiag V ![a2, a1] ![b2, b1] = XYoff c Zdiag V ![a1, a2] ![b1, b2] := by
      simp only [XYoff, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, t2, Op.tensor_apply,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsym_XYoff] at h0
    linear_combination h0 / 6
  have e1 := hXY_entry 0 1 0 1 (by decide) (by decide)
  have e2 := hXY_entry 1 2 1 2 (by decide) (by decide)
  have e3 := hXY_entry 0 2 0 2 (by decide) (by decide)
  have e4 := hXY_entry 0 1 2 1 (by decide) (by decide)
  have e5 := hXY_entry 0 1 0 2 (by decide) (by decide)
  have e7 := hXY_entry 0 2 1 2 (by decide) (by decide)
  simp only [XYoff, Zdiag, t2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Op.tensor_apply,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Ring.lie_def, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three] at e1 e2 e3 e4 e5 e7
  norm_num at e1 e2 e3 e4 e5 e7
  have h21_ne : V 1 2 ≠ 0 → V 2 1 ≠ 0 := fun h => by
    have heq := congrArg (fun X : Site => X 2 1) hVH.eq.symm
    simp only [Matrix.conjTranspose_apply] at heq; rw [heq]; exact star_ne_zero.mpr h
  have h20_eq : V 0 2 = 0 → V 2 0 = 0 := fun h => by
    have heq := congrArg (fun X : Site => X 2 0) hVH.eq.symm
    simp only [Matrix.conjTranspose_apply] at heq; rw [heq, h, star_zero]
  by_cases h02 : V 0 2 = 0
  · have h01 : V 0 1 ≠ 0 := hconn.1.resolve_right (not_not.mpr h02)
    have h12 : V 1 2 ≠ 0 := hconn.2.2.resolve_left (not_not.mpr h02)
    have h21 : V 2 1 ≠ 0 := h21_ne h12
    have h20 : V 2 0 = 0 := h20_eq h02
    rw [h02] at e1 e2 e4; rw [h20] at e4
    have hA1 : 3 * c * V 0 1 ^ 2 * (V 1 1 - V 0 0 - c) = 0 := by linear_combination e1
    have hA2 : 3 * c * V 1 2 ^ 2 * (V 2 2 - V 1 1 + c) = 0 := by linear_combination e2
    have hd1 : V 1 1 - V 0 0 - c = 0 :=
      (mul_eq_zero.mp hA1).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 h01))
    have hd2 : V 2 2 - V 1 1 + c = 0 :=
      (mul_eq_zero.mp hA2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero 2 h12))
    have hA4 : -6 * c ^ 2 * V 0 1 * V 2 1 = 0 := by
      linear_combination e4 + (3 / 2 : ℂ) * c * V 0 1 * V 2 1 * hd1 -
        (3 / 2 : ℂ) * c * V 0 1 * V 2 1 * hd2
    have hnz : -6 * c ^ 2 * V 0 1 * V 2 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) h01) h21
    exact hnz hA4
  · have e3' := e3.resolve_left hc
    have hd02_raw : 8 * V 0 2 ^ 2 * (V 2 2 - V 0 0) = 0 := by linear_combination -e3'
    have hd02 : V 2 2 - V 0 0 = 0 :=
      (mul_eq_zero.mp hd02_raw).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 h02))
    rcases hconn.2.1 with h01 | h12
    · have hB1 : 3 * c * V 0 1 * ((V 1 1 - V 0 0 - c) * V 0 1 + 3 * V 0 2 * V 2 1) = 0 := by
        linear_combination e1
      have hB5 : 3 * c * V 0 2 * ((V 1 1 - V 0 0 - 2 * c) * V 0 1 + 3 * V 0 2 * V 2 1) = 0 := by
        linear_combination e5 - 3 * c * V 0 1 * V 0 2 * hd02
      have eqB1 := (mul_eq_zero.mp hB1).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) h01)
      have eqB5 := (mul_eq_zero.mp hB5).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) h02)
      have hcontra : c * V 0 1 = 0 := by linear_combination eqB1 - eqB5
      exact mul_ne_zero hc h01 hcontra
    · have hC2 : 3 * c * V 1 2 * ((V 2 2 - V 1 1 + c) * V 1 2 - 3 * V 0 2 * V 1 0) = 0 := by
        linear_combination e2
      have hC7 : 3 * c * V 0 2 * ((V 2 2 - V 1 1 + 2 * c) * V 1 2 - 3 * V 0 2 * V 1 0) = 0 := by
        linear_combination e7 - 3 * c * V 0 2 * V 1 2 * hd02
      have eqC2 := (mul_eq_zero.mp hC2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) h12)
      have eqC7 := (mul_eq_zero.mp hC7).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) h02)
      have hcontra : c * V 1 2 = 0 := by linear_combination eqC7 - eqC2
      exact mul_ne_zero hc h12 hcontra

/-! ### Nonemptiness witness, scope, and main theorem -/

private theorem diagonal_of_commute_sz (P : Spin.Mat 2) (hz : Commute P (Spin.sz 2)) :
    P = Matrix.diagonal (fun i => P i i) := by
  ext i j
  by_cases e : i = j
  · subst j; simp
  rw [Matrix.diagonal_apply_ne _ e]
  have h := congrArg (fun A : Spin.Mat 2 => A i j) hz.eq
  simp only [Spin.sz, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hn : (i.val : ℂ) ≠ (j.val : ℂ) := by
    exact_mod_cast (show i.val ≠ j.val from fun he => e (Fin.ext he))
  have prod : P i j * ((i.val : ℂ) - j.val) = 0 := by
    calc
      P i j * ((i.val : ℂ) - j.val) =
          P i j * ((2 : ℂ) / 2 - j.val) - ((2 : ℂ) / 2 - i.val) * P i j := by ring
      _ = 0 := by simpa using sub_eq_zero.mpr h
  exact (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr hn)

private theorem idempotent_of_commute_sz_sx (P : Spin.Mat 2) (hP : P * P = P)
    (hz : Commute P (Spin.sz 2)) (hx : Commute P (Spin.sx 2)) : P = 0 ∨ P = 1 := by
  have hd := diagonal_of_commute_sz P hz
  have same (i j : Spin.Level 2) (hij : Spin.sx 2 i j ≠ 0) : P i i = P j j := by
    rw [hd] at hx
    have h := congrArg (fun A : Spin.Mat 2 => A i j) hx.eq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    exact mul_right_cancel₀ hij (h.trans (mul_comm _ _))
  have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h01 : P 0 0 = P 1 1 := same 0 1 (by
    norm_num [Spin.sx, Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.smul_apply, hr])
  have h12 : P 1 1 = P 2 2 := same 1 2 (by
    norm_num [Spin.sx, Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.smul_apply, hr])
  have allEq : (fun i => P i i) = fun _ => P 0 0 := by
    funext i; fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
  rw [allEq] at hd
  rw [hd, Matrix.diagonal_mul_diagonal] at hP
  have h := congrArg (fun A : Spin.Mat 2 => A 0 0) hP
  simp only [Matrix.diagonal_apply_eq] at h
  have hp : P 0 0 * (P 0 0 - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp hp with hzero | hone
  · left; rw [hd, hzero]; exact Matrix.diagonal_zero
  · right; rw [hd, sub_eq_zero.mp hone]; exact Matrix.diagonal_one

private theorem no_sector_example : ∃ p, rankOneNoCommonProjector p := by
  let n : Fin 8 → ℝ := fun a => if a = 2 then 1 else 0
  let p : Parameters := ⟨Matrix.of (fun a b => 1 * n a * n b), fun a => if a = 0 then 1 else 0⟩
  refine ⟨p, 1, n, one_ne_zero, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro a ha; simp [n, show a ≠ 2 by omega]
  · simp [n, ite_pow]
  · rintro ⟨P, _, hP, h0, h1, hz, hx⟩
    have az : axis n = Spin.sz 2 := by simp [axis, n, generator]
    have vx : potential p = Spin.sx 2 := by simp [potential, p, generator]
    rw [az] at hz; rw [vx] at hx
    exact (idempotent_of_commute_sz_sx P hP hz hx).elim h0 h1

private def canonDensity (p : Parameters) : Bond :=
  bondDensity p + Op.site (potential p) 0

private theorem canonDensity_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (canonDensity p) := by
  constructor
  · apply Matrix.IsHermitian.add (bondDensity_isHermitian p)
    change (Op.site (potential p) (0 : Fin 2)).IsHermitian
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1; funext i
    by_cases h : i = 0 <;> simp [Function.update, h, (potential_isHermitian p).eq]
  · intro N _ hN
    change Chain.translationSum .periodic hN (bondDensity p + Op.site (potential p) 0) =
      hamiltonian .periodic p N
    simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib,
      hamiltonian, hN, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]

private theorem bond_eq_rankOne {p : Parameters} {c : ℝ} {n : Fin 8 → ℝ}
    (hK : ∀ a b, p.K a b = c * n a * n b) :
    bondDensity p = (c : ℂ) • t2 (axis n) (axis n) := by
  ext s t
  simp only [bondDensity, hK, axis, t2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The periodic `rankOneNoCommonProjector` subdomain of `SpinOneNearestNeighbor` fails
`ParametrizedReshetikhinCondition`. -/
public theorem periodicRankOneNoCommonProjector :
    Tasks.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.periodic.rankOneNoCommonProjector where
  nonempty := no_sector_example
  applicable p _ :=
    ⟨by change 2 ≤ 3; decide, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩,
      canonDensity p, canonDensity_isBondDensity p⟩
  satisfies p hp := by
    obtain ⟨c, n, hc_real, hn3, hnorm, hK, hno_orig⟩ := hp
    have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_real
    obtain ⟨U, hUU, hUU', hUAU⟩ := exists_unitary_diag_axis hn3 hnorm
    let V : Site := U.conjTranspose * potential p * U
    have hVH : V.IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (potential_isHermitian p).eq, Matrix.mul_assoc]
    have hVtr : V.trace = 0 := by
      simp only [V]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul, potential_trace p]
    have hno_V : ¬∃ P : Site, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
        Commute P Zdiag ∧ Commute P V := by
      rintro ⟨P, hPH, hPP, hP0, hP1, hPZ, hPV⟩
      let Q : Site := U * P * U.conjTranspose
      refine hno_orig ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.IsHermitian]
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPH.eq,
          Matrix.mul_assoc]
      · simp only [Q]
        calc
          U * P * U.conjTranspose * (U * P * U.conjTranspose)
              = U * P * (U.conjTranspose * U) * P * U.conjTranspose := by simp only [Matrix.mul_assoc]
          _ = U * (P * P) * U.conjTranspose := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * P * U.conjTranspose := by rw [hPP]
      · intro hQ0; apply hP0
        calc
          P = (U.conjTranspose * U) * P * (U.conjTranspose * U) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
          _ = U.conjTranspose * Q * U := by simp only [Q, Matrix.mul_assoc]
          _ = 0 := by rw [hQ0, Matrix.mul_zero, Matrix.zero_mul]
      · intro hQ1; apply hP1
        calc
          P = (U.conjTranspose * U) * P * (U.conjTranspose * U) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
          _ = U.conjTranspose * Q * U := by simp only [Q, Matrix.mul_assoc]
          _ = 1 := by rw [hQ1, Matrix.mul_one, hUU]
      · have hAeq : axis n = U * Zdiag * U.conjTranspose := by
          rw [← hUAU]
          calc
            axis n = (U * U.conjTranspose) * axis n * (U * U.conjTranspose) := by
              rw [hUU', Matrix.one_mul, Matrix.mul_one]
            _ = U * (U.conjTranspose * axis n * U) * U.conjTranspose := by simp only [Matrix.mul_assoc]
        rw [Commute, SemiconjBy, hAeq]
        simp only [Q]
        calc
          U * P * U.conjTranspose * (U * Zdiag * U.conjTranspose)
              = U * (P * Zdiag) * U.conjTranspose := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U.conjTranspose U, hUU, Matrix.one_mul]
          _ = U * (Zdiag * P) * U.conjTranspose := by rw [hPZ.eq]
          _ = U * Zdiag * U.conjTranspose * (U * P * U.conjTranspose) := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U.conjTranspose U, hUU, Matrix.one_mul]
      · have hVeq : potential p = U * V * U.conjTranspose := by
          calc
            potential p = (U * U.conjTranspose) * potential p * (U * U.conjTranspose) := by
              rw [hUU', Matrix.one_mul, Matrix.mul_one]
            _ = U * V * U.conjTranspose := by simp only [V, Matrix.mul_assoc]
        rw [Commute, SemiconjBy, hVeq]
        simp only [Q]
        calc
          U * P * U.conjTranspose * (U * V * U.conjTranspose)
              = U * (P * V) * U.conjTranspose := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U.conjTranspose U, hUU, Matrix.one_mul]
          _ = U * (V * P) * U.conjTranspose := by rw [hPV.eq]
          _ = U * V * U.conjTranspose * (U * P * U.conjTranspose) := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U.conjTranspose U, hUU, Matrix.one_mul]
    have hconn := offdiag_connected_of_no_common_proj hVH hno_V
    rintro ⟨ε, hε, h, hsmooth, _, hbond, hloc⟩
    let g : ℝ → Bond := fun t => conjU U (h t)
    have hgsmooth : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε) :=
      (conjUCLM U).contDiff.comp_contDiffOn hsmooth
    have hderiv_g (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : deriv g t = conjU U (deriv h t) := by
      have hdiff : DifferentiableAt ℝ h t :=
        (hsmooth.differentiableOn (by simp) t ht).differentiableAt
          (IsOpen.mem_nhds isOpen_Ioo ht)
      exact ((conjUCLM U).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
    have hgloc (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : ∃ K, LocalIdentity (g t) (deriv g t) K := by
      obtain ⟨K, hK⟩ := hloc t ht
      refine ⟨conjU U K, ?_⟩
      rw [hderiv_g t ht]
      exact conjU_localIdentity hUU hUU' hK
    have hg0_eq3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) (g 0) =
        Chain.translationSum .periodic (by decide : 2 ≤ 3)
          ((c : ℂ) • t2 Zdiag Zdiag + Op.site V 0) := by
      let h0b : Bond := h 0
      have h3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) h0b =
          Chain.translationSum .periodic (by decide : 2 ≤ 3) (canonDensity p) :=
        (hbond.2 3 (by change 2 ≤ 3; decide) (by decide)).trans
          ((canonDensity_isBondDensity p).2 3 (by change 2 ≤ 3; decide) (by decide)).symm
      have hconj := congrArg (conjU U) h3
      have hts_conj (X : Bond) :
          conjU U (Chain.translationSum .periodic (by decide : 2 ≤ 3) X) =
            Chain.translationSum .periodic (by decide : 2 ≤ 3) (conjU U X) := by
        simp only [Chain.translationSum, Boundary.starts, conjU_sum, conjU_embed hUU]
      rw [hts_conj, hts_conj] at hconj
      have hcanon : conjU U (canonDensity p) = (c : ℂ) • t2 Zdiag Zdiag + Op.site V 0 := by
        dsimp only [canonDensity]
        rw [bond_eq_rankOne hK, conjU_add, conjU_smul, conjU_t2, conjU_site hUU, hUAU]
      simpa only [g, hcanon] using hconj
    obtain ⟨G, s, hg0⟩ := decompose_diag_density hVtr hg0_eq3
    obtain ⟨h0_mem, h1_mem⟩ := deriv_localIdentity_mem_Vtel hε hgsmooth hgloc
    let h0 : Bond := hFull (c : ℂ) Zdiag V G
    have h0_mem' : dcOp h0 + Complex.I • Li h0 (deriv g 0) ∈ Vtel := by
      simpa only [hg0, Lin, dcOp_add_scalar, Li_add_scalar] using h0_mem
    have h1_mem' : Dop h0 (deriv g 0) + Complex.I • Li h0 (deriv (deriv g) 0) ∈ Vtel := by
      simpa only [hg0, Lin, Dop_add_scalar, Li_add_scalar] using h1_mem
    have hE0_mem : dcOp h0 + Complex.I • Li h0 (Complex.I • E0r (c : ℂ) Zdiag V G) ∈ Vtel := by
      have h := dcOp_sub_Li_E0r_mem_Vtel (c : ℂ) Zdiag V G
      have heq : dcOp h0 + Complex.I • Li h0 (Complex.I • E0r (c : ℂ) Zdiag V G) =
          dcOp h0 - Li h0 (E0r (c : ℂ) Zdiag V G) := by
        rw [Li_smul_right, smul_smul, Complex.I_mul_I, neg_one_smul, sub_eq_add_neg]
      rw [heq]; exact h
    let Δ : Bond := deriv g 0 - Complex.I • E0r (c : ℂ) Zdiag V G
    have hΔ_mem : Li (hSym (c : ℂ) Zdiag V) Δ ∈ Vtel := by
      have hsub := Vtel.sub_mem h0_mem' hE0_mem
      have h1 : (dcOp h0 + Complex.I • Li h0 (deriv g 0)) -
          (dcOp h0 + Complex.I • Li h0 (Complex.I • E0r (c : ℂ) Zdiag V G)) =
          Complex.I • Li h0 Δ := by
        rw [Li_sub_right]; module
      rw [h1] at hsub
      have h2 := Vtel.smul_mem (-Complex.I) hsub
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h2
      have h3 := Vtel.sub_mem h2 (Li_gauge_mem_Vtel G Δ)
      simpa only [h0, hFull, Li_add_left, add_sub_cancel_right] using h3
    obtain ⟨β, γ, B, hΔ_form⟩ := ker_Li_hSym hc hVH hVtr hconn hΔ_mem
    let B' : Site := B - β • G
    have hdg0_eq : deriv g 0 =
        Complex.I • E0r (c : ℂ) Zdiag V G + β • h0 + hGauge B' + γ • 1 := by
      have h1 : deriv g 0 = Complex.I • E0r (c : ℂ) Zdiag V G + Δ := by dsimp only [Δ]; abel
      rw [h1, hΔ_form]
      simp only [h0, hFull, hGauge, B', t2_sub_left, t2_sub_right, t2_smul_left, t2_smul_right,
        smul_add, smul_sub]
      module
    have hstep5_1 : Dop h0 (Complex.I • E0r (c : ℂ) Zdiag V G) +
        Li h0 (Complex.I • deriv (deriv g) 0 + (3 * β) • E0r (c : ℂ) Zdiag V G +
          ((c : ℂ) • E1Z Zdiag B' + E1V V B')) ∈ Vtel := by
      have hA := h1_mem'
      simp only [hdg0_eq, Dop_add_right, Dop_smul_right, Dop_one_right, smul_zero, add_zero,
        Dop_self] at hA
      have hB := Vtel.smul_mem (3 * β) (dcOp_sub_Li_E0r_mem_Vtel (c : ℂ) Zdiag V G)
      have hC := Dop_gauge_sub_Li_dE0r_mem_Vtel (c : ℂ) Zdiag V G B'
      have hres := Vtel.sub_mem (Vtel.sub_mem hA hB) hC
      convert hres using 1
      simp only [h0, Dop_smul_right, Li_add_right, Li_smul_right, smul_sub, smul_smul]
      module
    let F_raw : Bond := (-Complex.I) • (Complex.I • deriv (deriv g) 0 +
      (3 * β) • E0r (c : ℂ) Zdiag V G + ((c : ℂ) • E1Z Zdiag B' + E1V V B'))
    have hstep5_2 : Dop h0 (E0r (c : ℂ) Zdiag V G) + Li (hSym (c : ℂ) Zdiag V) F_raw ∈ Vtel := by
      have h1 := Vtel.smul_mem (-Complex.I) hstep5_1
      have h2 : (-Complex.I) • (Dop h0 (Complex.I • E0r (c : ℂ) Zdiag V G) +
          Li h0 (Complex.I • deriv (deriv g) 0 + (3 * β) • E0r (c : ℂ) Zdiag V G +
            ((c : ℂ) • E1Z Zdiag B' + E1V V B'))) =
          Dop h0 (E0r (c : ℂ) Zdiag V G) + Li h0 F_raw := by
        rw [smul_add, Dop_smul_right, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
          ← Li_smul_right]
      rw [h2] at h1
      have h3 := Vtel.sub_mem h1 (Li_gauge_mem_Vtel G F_raw)
      simpa only [h0, hFull, Li_add_left, ← add_assoc, add_sub_cancel_right] using h3
    let R : Bond := F_raw + (FG1 (c : ℂ) Zdiag V G + FG2 (c : ℂ) Zdiag V G) - F0 (c : ℂ) Zdiag V
    have hstep5_final : leftBond (XY (c : ℂ) Zdiag V) + Li (hSym (c : ℂ) Zdiag V) R ∈ Vtel := by
      have hG := Dop_E0r_sub_Dop_Esymr_mem_Vtel (c : ℂ) Zdiag V G
      have hW := W3_sub_leftBond_XY_mem_Vtel (c : ℂ) Zdiag V
      have hcomb := Vtel.sub_mem (Vtel.sub_mem hstep5_2 hG) hW
      convert hcomb using 1
      simp only [h0, R, Li_sub_right, Li_add_right]
      abel
    exact contradiction_of_XY_add_Li_mem_Vtel hc hVH hconn hstep5_final

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition
