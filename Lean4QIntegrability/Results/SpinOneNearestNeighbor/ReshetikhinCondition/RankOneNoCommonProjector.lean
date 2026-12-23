module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Basis-free refutation of `ReshetikhinCondition` on `SpinOneNearestNeighbor`
(periodic, `rankOneNoCommonProjector`).

Let `A = axis n` (`∀ a ≥ 3, n a = 0`, `∑ n a ^ 2 = 1`) and `V = potential p`.
1. From the `N = 3` periodic bond sum, every `h ∈ D(H)` decomposes as
   `h = c • (A ⊗ A) + U ⊗ 1 + 1 ⊗ W + s • 1` with `c ≠ 0`, traceless Hermitian `U, W`,
   and `U + W = V`.
2. Let `P₀ = (A² + A)/2`, `P₁ = 1 - A²`, `P₂ = (A² - A)/2` (eigenvalues `1, 0, -1`)
   and `Q = A² - (2/3) 1`. For every `K`, `rightBond K - leftBond K` has zero trace against
   `A ⊗ M ⊗ A` (for any `M`) and against `Q ⊗ N ⊗ 1 + 1 ⊗ Q ⊗ N` (for traceless `N`).
3. Probing `C = ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆` with
   `M = P_β (U - W) P_α` (`α ≠ β`) gives `4 c² (λ_α - λ_β)² ‖P_α (U - W) P_β‖_F² = 0`,
   hence `Commute A (U - W)`.
4. Probing `C` with `N = P_β V P_α` (`α ≠ β`) then gives
   `c² (λ_α - λ_β)² ‖P_α V P_β‖_F² = 0`, hence `Commute A V`, producing the common
   orthogonal projector `P₀` and contradicting `rankOneNoCommonProjector p`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

private abbrev Site := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Bond := Op (Fin 3) (Fin 2)
private abbrev Triple := Op (Fin 3) (Fin 3)

/-! ### Basic generator and dipole identities -/

private theorem sqrt_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem generator_trace (a : Fin 8) : (generator a).trace = 0 := by
  fin_cases a <;>
    norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, generator, Spin.sx, Spin.sy,
      Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.smul_apply,
      Matrix.diagonal_apply]

private theorem potential_trace (p : Parameters) : (potential p).trace = 0 := by
  rw [potential, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [Matrix.trace_smul, generator_trace, smul_zero]

private theorem potential_isHermitian (p : Parameters) : (potential p).IsHermitian := by
  rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian a).eq, Complex.star_def,
      Complex.conj_ofReal]

private theorem axis_isHermitian (n : Fin 8 → ℝ) : (axis n).IsHermitian := by
  rw [Matrix.IsHermitian, axis, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian a).eq, Complex.star_def,
      Complex.conj_ofReal]

private theorem axis_trace (n : Fin 8 → ℝ) : (axis n).trace = 0 := by
  rw [axis, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [Matrix.trace_smul, generator_trace, smul_zero]

private theorem axis_eq_dipole {n : Fin 8 → ℝ} (hn3 : ∀ a : Fin 8, 3 ≤ a.val → n a = 0) :
    axis n = (n 0 : ℂ) • generator 0 + (n 1 : ℂ) • generator 1 + (n 2 : ℂ) • generator 2 := by
  unfold axis
  rw [Fin.sum_univ_eight]
  simp [hn3 3 (by decide), hn3 4 (by decide), hn3 5 (by decide), hn3 6 (by decide),
    hn3 7 (by decide)]

private theorem norm_eq_dipole {n : Fin 8 → ℝ} (hn3 : ∀ a : Fin 8, 3 ≤ a.val → n a = 0)
    (hnorm : (∑ a : Fin 8, n a ^ 2) = 1) :
    (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
  have h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [Fin.sum_univ_eight] at hnorm
    simpa [hn3 3 (by decide), hn3 4 (by decide), hn3 5 (by decide), hn3 6 (by decide),
      hn3 7 (by decide)] using hnorm
  exact_mod_cast h

private theorem dipole_sq_trace (a b c : ℂ) :
    ((a • generator 0 + b • generator 1 + c • generator 2) *
      (a • generator 0 + b • generator 1 + c • generator 2)).trace =
      2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, generator, Spin.sx, Spin.sy, Spin.sz,
    Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.diagonal_apply]
  ring_nf
  norm_num [sqrt_sq, Complex.I_sq]
  ring

private theorem dipole_cube (a b c : ℂ) :
    let D := a • generator 0 + b • generator 1 + c • generator 2
    D * D * D = (a ^ 2 + b ^ 2 + c ^ 2) • D := by
  intro D
  have sqrt_cube : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, sqrt_sq, mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_succ, generator, Spin.sx, Spin.sy, Spin.sz, Spin.lowering_apply,
      Spin.raising, Spin.Level, Matrix.diagonal_apply] <;>
    ring_nf <;> norm_num [sqrt_sq, sqrt_cube, Complex.I_sq] <;> ring

private theorem axis_sq_trace {n : Fin 8 → ℝ} (hn3 : ∀ a : Fin 8, 3 ≤ a.val → n a = 0)
    (hnorm : (∑ a : Fin 8, n a ^ 2) = 1) : (axis n * axis n).trace = 2 := by
  rw [axis_eq_dipole hn3, dipole_sq_trace, norm_eq_dipole hn3 hnorm, mul_one]

private theorem axis_cube {n : Fin 8 → ℝ} (hn3 : ∀ a : Fin 8, 3 ≤ a.val → n a = 0)
    (hnorm : (∑ a : Fin 8, n a ^ 2) = 1) : axis n * axis n * axis n = axis n := by
  rw [axis_eq_dipole hn3, dipole_cube, norm_eq_dipole hn3 hnorm, one_smul]

/-! ### Tensor, bond, and trace helpers -/

private theorem trace_tensor_two (A B : Site) :
    (Op.tensor ![A, B]).trace = A.trace * B.trace := by
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun s => (s 1, s 0)
      invFun := fun p => ![p.2, p.1]
      left_inv := fun s => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  calc
    (Op.tensor ![A, B]).trace = ∑ s : Fin 2 → Fin 3, A (s 0) (s 0) * B (s 1) (s 1) := by
      simp [Matrix.trace, Matrix.diag_apply, Op.tensor_apply, Fin.prod_univ_two]
    _ = ∑ p : Fin 3 × Fin 3, A p.2 p.2 * B p.1 p.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = A.trace * B.trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]

private theorem trace_tensor_three (A B C : Site) :
    (Op.tensor ![A, B, C]).trace = A.trace * B.trace * C.trace := by
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun s => (s 2, s 1, s 0)
      invFun := fun p => ![p.2.2, p.2.1, p.1]
      left_inv := fun s => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  calc
    (Op.tensor ![A, B, C]).trace =
        ∑ s : Fin 3 → Fin 3, A (s 0) (s 0) * B (s 1) (s 1) * C (s 2) (s 2) := by
      simp [Matrix.trace, Matrix.diag_apply, Op.tensor_apply, Fin.prod_univ_three]
    _ = ∑ p : Fin 3 × Fin 3 × Fin 3, A p.2.2 p.2.2 * B p.2.1 p.2.1 * C p.1 p.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ c : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3, A a a * B b b * C c c := by
      simp only [Fintype.sum_prod_type]
    _ = (∑ a : Fin 3, A a a) * (∑ b : Fin 3, B b b) * (∑ c : Fin 3, C c c) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ = A.trace * B.trace * C.trace := rfl

private theorem tensor3_mul (A B C D E F : Site) :
    Op.tensor ![A, B, C] * Op.tensor ![D, E, F] = Op.tensor ![A * D, B * E, C * F] := by
  rw [Op.tensor_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem site0_eq (M : Site) : Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
  ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]

private theorem site1_eq (M : Site) : Op.site M (1 : Fin 2) = Op.tensor ![1, M] := by
  ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]

private theorem leftBond_tensor (A B : Site) :
    leftBond (Op.tensor ![A, B]) = Op.tensor ![A, B, 1] := by
  ext s t
  simp [leftBond, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.prod_univ_three,
    Chain.shift_apply, Chain.offset, Matrix.one_apply, Fin.forall_fin_succ]

private theorem rightBond_tensor (A B : Site) :
    rightBond (Op.tensor ![A, B]) = Op.tensor ![1, A, B] := by
  ext s t
  simp [rightBond, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.prod_univ_three,
    Chain.shift_apply, Chain.offset, Matrix.one_apply, Fin.forall_fin_succ]

private theorem one_tensor3 : (1 : Triple) = Op.tensor ![1, 1, 1] := by
  ext s t
  simp [Op.tensor_apply, Fin.prod_univ_three, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]
  by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1 <;> by_cases h2 : s 2 = t 2 <;>
    simp [h0, h1, h2]

private theorem leftBond_add (A B : Bond) : leftBond (A + B) = leftBond A + leftBond B :=
  Op.embed_add _ A B

private theorem rightBond_add (A B : Bond) : rightBond (A + B) = rightBond A + rightBond B :=
  Op.embed_add _ A B

private theorem leftBond_smul (c : ℂ) (A : Bond) : leftBond (c • A) = c • leftBond A :=
  Op.embed_smul _ c A

private theorem rightBond_smul (c : ℂ) (A : Bond) : rightBond (c • A) = c • rightBond A :=
  Op.embed_smul _ c A

private theorem leftBond_zero : leftBond (0 : Bond) = 0 := Op.embed_zero _
private theorem rightBond_zero : rightBond (0 : Bond) = 0 := Op.embed_zero _

/-! ### Decomposition of any periodic bond density -/

private def pt2 (M : Bond) : Site := Matrix.of fun x y => ∑ z : Fin 3, M ![x, z] ![y, z]
private def pt1 (M : Bond) : Site := Matrix.of fun x y => ∑ z : Fin 3, M ![z, x] ![z, y]

private def strict2 (M : Bond) : Bond :=
  M - (1 / 3 : ℂ) • Op.site (pt2 M) 0 - (1 / 3 : ℂ) • Op.site (pt1 M) 1 +
    ((1 / 9 : ℂ) * M.trace) • 1

private def bondTrace (X : Triple) : Bond :=
  Matrix.of fun s t => (1 / 3 : ℂ) * ∑ z : Fin 3, X ![s 0, s 1, z] ![t 0, t 1, z]

private def siteTrace (X : Triple) : Site :=
  Matrix.of fun x y => (1 / 9 : ℂ) * ∑ z : Fin 3, ∑ w : Fin 3, X ![x, z, w] ![y, z, w]

private theorem pt_isHermitian {M : Bond} (hM : M.IsHermitian) :
    (pt2 M).IsHermitian ∧ (pt1 M).IsHermitian := by
  constructor
  · ext x y
    simp only [pt2, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    exact Finset.sum_congr rfl fun z _ => by
      have h := congrArg (fun X : Bond => X ![x, z] ![y, z]) hM.eq
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  · ext x y
    simp only [pt1, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    exact Finset.sum_congr rfl fun z _ => by
      have h := congrArg (fun X : Bond => X ![z, x] ![z, y]) hM.eq
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h

private theorem trace_real_of_hermitian {M : Bond} (hM : M.IsHermitian) :
    star M.trace = M.trace := by
  rw [← Matrix.trace_conjTranspose, hM.eq]

private theorem trace_pt2 (M : Bond) : (pt2 M).trace = M.trace := by
  let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun s => (s 0, s 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun s => funext fun i => by fin_cases i <;> rfl }
  rw [Matrix.trace, Matrix.trace]
  change ∑ x : Fin 3, ∑ z : Fin 3, M ![x, z] ![x, z] = ∑ s : Fin 2 → Fin 3, M s s
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem trace_pt1 (M : Bond) : (pt1 M).trace = M.trace := by
  let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p => ![p.2, p.1]
      invFun := fun s => (s 1, s 0)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun s => funext fun i => by fin_cases i <;> rfl }
  rw [Matrix.trace, Matrix.trace]
  change ∑ x : Fin 3, ∑ z : Fin 3, M ![z, x] ![z, x] = ∑ s : Fin 2 → Fin 3, M s s
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem bondTrace_embed0 (M : Bond) (s t : Fin 2 → Fin 3) :
    (∑ z : Fin 3, Op.embed (Chain.shift 0 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z]) = 3 * M ![s 0, s 1] ![t 0, t 1] := by
  have hterm : ∀ z : Fin 3, Op.embed (Chain.shift 0 (by decide : 2 ≤ 3)) M
      ![s 0, s 1, z] ![t 0, t 1, z] = M ![s 0, s 1] ![t 0, t 1] := fun z => by
    have hcond : ∀ i : Fin 3, (∀ a : Fin 2, Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) a ≠ i) →
        (![s 0, s 1, z] : Fin 3 → Fin 3) i = ![t 0, t 1, z] i := by
      intro i hi
      fin_cases i
      · exact absurd (by decide) (hi 0)
      · exact absurd (by decide) (hi 1)
      · rfl
    rw [Op.embed_apply, ite_eq_left hcond]
    congr 1 <;> funext j <;> fin_cases j <;> rfl
  rw [Finset.sum_congr rfl fun z _ => hterm z]
  simp

private theorem bondTrace_embed1 (M : Bond) (s t : Fin 2 → Fin 3) :
    (∑ z : Fin 3, Op.embed (Chain.shift 1 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z]) = Op.site (pt2 M) 1 ![s 0, s 1] ![t 0, t 1] := by
  by_cases h0 : s 0 = t 0
  · have hterm : ∀ z : Fin 3, Op.embed (Chain.shift 1 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z] = M ![s 1, z] ![t 1, z] := fun z => by
      have hcond : ∀ i : Fin 3, (∀ a : Fin 2, Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) a ≠ i) →
          (![s 0, s 1, z] : Fin 3 → Fin 3) i = ![t 0, t 1, z] i := by
        intro i hi
        fin_cases i
        · exact h0
        · exact absurd (by decide) (hi 0)
        · exact absurd (by decide) (hi 1)
      rw [Op.embed_apply, ite_eq_left hcond]
      congr 1 <;> funext j <;> fin_cases j <;> rfl
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    simp [h0, pt2, Op.site, Op.tensor_apply, Fin.prod_univ_two]
  · have hterm : ∀ z : Fin 3, Op.embed (Chain.shift 1 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z] = 0 := fun z => by
      rw [Op.embed_apply, ite_eq_right]
      intro hc
      exact h0 (hc 0 fun a => by fin_cases a <;> decide)
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    simp [h0, Op.site, Op.tensor_apply, Fin.prod_univ_two]

private theorem bondTrace_embed2 (M : Bond) (s t : Fin 2 → Fin 3) :
    (∑ z : Fin 3, Op.embed (Chain.shift 2 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z]) = Op.site (pt1 M) 0 ![s 0, s 1] ![t 0, t 1] := by
  by_cases h1 : s 1 = t 1
  · have hterm : ∀ z : Fin 3, Op.embed (Chain.shift 2 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z] = M ![z, s 0] ![z, t 0] := fun z => by
      have hcond : ∀ i : Fin 3, (∀ a : Fin 2, Chain.shift (2 : Fin 3) (by decide : 2 ≤ 3) a ≠ i) →
          (![s 0, s 1, z] : Fin 3 → Fin 3) i = ![t 0, t 1, z] i := by
        intro i hi
        fin_cases i
        · exact absurd (by decide) (hi 1)
        · exact h1
        · exact absurd (by decide) (hi 0)
      rw [Op.embed_apply, ite_eq_left hcond]
      congr 1 <;> funext j <;> fin_cases j <;> rfl
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    simp [h1, pt1, Op.site, Op.tensor_apply, Fin.prod_univ_two]
  · have hterm : ∀ z : Fin 3, Op.embed (Chain.shift 2 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z] = 0 := fun z => by
      rw [Op.embed_apply, ite_eq_right]
      intro hc
      exact h1 (hc 1 fun a => by fin_cases a <;> decide)
    rw [Finset.sum_congr rfl fun z _ => hterm z]
    simp [h1, Op.site, Op.tensor_apply, Fin.prod_univ_two]

private theorem bondTrace_sum3 (M : Bond) :
    bondTrace (Chain.translationSum .periodic (by decide : 2 ≤ 3) M) =
      M + (1 / 3 : ℂ) • Op.site (pt2 M) 1 + (1 / 3 : ℂ) • Op.site (pt1 M) 0 := by
  ext s t
  have hs : s = ![s 0, s 1] := funext fun i => by fin_cases i <;> rfl
  have ht : t = ![t 0, t 1] := funext fun i => by fin_cases i <;> rfl
  have hsum : bondTrace (Chain.translationSum .periodic (by decide : 2 ≤ 3) M) s t =
      (1 / 3 : ℂ) * (
        (∑ z : Fin 3, Op.embed (Chain.shift 0 (by decide : 2 ≤ 3)) M ![s 0, s 1, z] ![t 0, t 1, z]) +
        (∑ z : Fin 3, Op.embed (Chain.shift 1 (by decide : 2 ≤ 3)) M ![s 0, s 1, z] ![t 0, t 1, z]) +
        (∑ z : Fin 3, Op.embed (Chain.shift 2 (by decide : 2 ≤ 3)) M ![s 0, s 1, z] ![t 0, t 1, z])) := by
    rw [bondTrace, Matrix.of_apply, Chain.translationSum, Boundary.starts]
    simp only [Matrix.sum_apply, Fin.sum_univ_three, Finset.sum_add_distrib]
  rw [hsum, bondTrace_embed0, bondTrace_embed1, bondTrace_embed2]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show M ![s 0, s 1] ![t 0, t 1] = M s t by rw [← hs, ← ht],
      show Op.site (pt2 M) 1 ![s 0, s 1] ![t 0, t 1] = Op.site (pt2 M) 1 s t by rw [← hs, ← ht],
      show Op.site (pt1 M) 0 ![s 0, s 1] ![t 0, t 1] = Op.site (pt1 M) 0 s t by rw [← hs, ← ht]]
  ring

private theorem strict2_add (A B : Bond) : strict2 (A + B) = strict2 A + strict2 B := by
  ext s t
  simp only [strict2, pt1, pt2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_add,
    Finset.sum_add_distrib, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strict2_smul (c : ℂ) (A : Bond) : strict2 (c • A) = c • strict2 A := by
  ext s t
  simp only [strict2, pt1, pt2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_smul,
    ← Finset.mul_sum, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strict2_site (M : Site) (j : Fin 2) : strict2 (Op.site M j) = 0 := by
  fin_cases j
  · have h2 : pt2 (Op.site M 0) = (3 : ℂ) • M := by
      ext x y; simp [pt2, Op.site, Op.tensor_apply, Fin.prod_univ_two]
    have h1 : pt1 (Op.site M 0) = M.trace • 1 := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp [pt1, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
      · simp [pt1, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply_ne hxy]
    have ht : (Op.site M (0 : Fin 2)).trace = 3 * M.trace := by
      rw [site0_eq, trace_tensor_two, Matrix.trace_one, Fintype.card_fin]; ring
    change Op.site M 0 - (1 / 3 : ℂ) • Op.site (pt2 (Op.site M 0)) 0 -
        (1 / 3 : ℂ) • Op.site (pt1 (Op.site M 0)) 1 +
        ((1 / 9 : ℂ) * (Op.site M 0).trace) • 1 = 0
    rw [h2, h1, ht]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
    by_cases h0 : s 0 = t 0 <;> by_cases h1' : s 1 = t 1
    · have : s = t := funext fun i => by fin_cases i <;> assumption
      subst this; simp; ring
    · have : s ≠ t := fun e => h1' (congrFun e 1)
      simp [this, h1']
    · have : s ≠ t := fun e => h0 (congrFun e 0)
      simp [this, h0]; ring
    · have : s ≠ t := fun e => h0 (congrFun e 0)
      simp [this, h0, h1']
  · have h1 : pt1 (Op.site M 1) = (3 : ℂ) • M := by
      ext x y; simp [pt1, Op.site, Op.tensor_apply, Fin.prod_univ_two]
    have h2 : pt2 (Op.site M 1) = M.trace • 1 := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp [pt2, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
      · simp [pt2, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply_ne hxy]
    have ht : (Op.site M (1 : Fin 2)).trace = 3 * M.trace := by
      rw [site1_eq, trace_tensor_two, Matrix.trace_one, Fintype.card_fin]; ring
    change Op.site M 1 - (1 / 3 : ℂ) • Op.site (pt2 (Op.site M 1)) 0 -
        (1 / 3 : ℂ) • Op.site (pt1 (Op.site M 1)) 1 +
        ((1 / 9 : ℂ) * (Op.site M 1).trace) • 1 = 0
    rw [h2, h1, ht]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
    by_cases h0 : s 0 = t 0 <;> by_cases h1' : s 1 = t 1
    · have : s = t := funext fun i => by fin_cases i <;> assumption
      subst this; simp; ring
    · have : s ≠ t := fun e => h1' (congrFun e 1)
      simp [this, h1']; ring
    · have : s ≠ t := fun e => h0 (congrFun e 0)
      simp [this, h0]
    · have : s ≠ t := fun e => h0 (congrFun e 0)
      simp [this, h0, h1']

private theorem strict2_tensor_traceless (A B : Site) (hA : A.trace = 0) (hB : B.trace = 0) :
    strict2 (Op.tensor ![A, B]) = Op.tensor ![A, B] := by
  have h2 : pt2 (Op.tensor ![A, B]) = 0 := by
    ext x y
    simp only [pt2, Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum]
    change A x y * B.trace = 0; rw [hB, mul_zero]
  have h1 : pt1 (Op.tensor ![A, B]) = 0 := by
    ext x y
    simp only [pt1, Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.sum_mul]
    change A.trace * B x y = 0; rw [hA, zero_mul]
  have ht : (Op.tensor ![A, B]).trace = 0 := by rw [trace_tensor_two, hA, zero_mul]
  have z0 : Op.site (0 : Site) (0 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  have z1 : Op.site (0 : Site) (1 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  simp [strict2, h2, h1, ht, z0, z1]

private theorem bond_sum_eq_ham (p : Parameters) {N : ℕ} (hN : 2 ≤ N) :
    Chain.translationSum .periodic hN (bondDensity p + Op.site (potential p) 0) =
      hamiltonian .periodic p N := by
  simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib,
    hamiltonian, hN, ↓reduceDIte]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]

private theorem siteTrace_sum3 (M : Bond) :
    siteTrace (Chain.translationSum .periodic (by decide : 2 ≤ 3) M) =
      (1 / 3 : ℂ) • pt2 M + (1 / 3 : ℂ) • pt1 M + ((1 / 9 : ℂ) * M.trace) • 1 := by
  have h := bondTrace_sum3 M
  ext x y
  have lhs : siteTrace (Chain.translationSum .periodic (by decide : 2 ≤ 3) M) x y =
      (1 / 3 : ℂ) * ∑ w : Fin 3,
        bondTrace (Chain.translationSum .periodic (by decide : 2 ≤ 3) M) ![x, w] ![y, w] := by
    let X := Chain.translationSum .periodic (by decide : 2 ≤ 3) M
    change (1 / 9 : ℂ) * ∑ z : Fin 3, ∑ w : Fin 3, X ![x, z, w] ![y, z, w] =
      (1 / 3 : ℂ) * ∑ w : Fin 3, (1 / 3 : ℂ) * ∑ z : Fin 3, X ![x, w, z] ![y, w, z]
    rw [← Finset.mul_sum, ← mul_assoc, show (1 / 9 : ℂ) = (1 / 3 : ℂ) * (1 / 3 : ℂ) by norm_num]
  rw [lhs, h]
  have s0 : ∑ w : Fin 3, M ![x, w] ![y, w] = pt2 M x y := rfl
  have s1 : ∑ w : Fin 3, Op.site (pt2 M) (1 : Fin 2) ![x, w] ![y, w] =
      if x = y then (pt2 M).trace else 0 := by
    by_cases hxy : x = y
    · subst hxy
      simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
    · simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply_ne hxy, hxy]
  have s2 : ∑ w : Fin 3, Op.site (pt1 M) (0 : Fin 2) ![x, w] ![y, w] = 3 * pt1 M x y := by
    simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, s0, s1, s2, trace_pt2, Matrix.one_apply]
  split_ifs <;> ring

private theorem decompose_density {p : Parameters} {c : ℝ} {n : Fin 8 → ℝ}
    (hK : ∀ a b, p.K a b = c * n a * n b)
    {h : Bond} (hh : IsBondDensity (periodic.family p) h) :
    ∃ U W : Site, ∃ s : ℂ,
      U.IsHermitian ∧ W.IsHermitian ∧ U.trace = 0 ∧ W.trace = 0 ∧ U + W = potential p ∧
      h = (c : ℂ) • Op.tensor ![axis n, axis n] + Op.site U 0 + Op.site W 1 + s • 1 := by
  let h0 : Bond := bondDensity p + Op.site (potential p) 0
  have heq3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) h =
      Chain.translationSum .periodic (by decide : 2 ≤ 3) h0 :=
    (hh.2 3 (by change 2 ≤ 3; decide) (by decide)).trans (bond_sum_eq_ham p (by decide)).symm
  have hs : strict2 h = strict2 h0 := by
    have hb := congrArg (fun X => strict2 (bondTrace X)) heq3
    simpa only [bondTrace_sum3, strict2_add, strict2_smul, strict2_site, smul_zero, add_zero] using hb
  have hbond : bondDensity p = (c : ℂ) • Op.tensor ![axis n, axis n] := by
    ext s t
    rw [Matrix.smul_apply, smul_eq_mul, Op.tensor_apply, Fin.prod_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [bondDensity, hK, axis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Op.tensor_apply, Fin.prod_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hstrict : strict2 h = (c : ℂ) • Op.tensor ![axis n, axis n] := by
    rw [hs]
    change strict2 (bondDensity p + Op.site (potential p) 0) = _
    rw [strict2_add, strict2_site, add_zero, hbond, strict2_smul,
      strict2_tensor_traceless _ _ (axis_trace n) (axis_trace n)]
  have hU_pt : (pt2 h).IsHermitian ∧ (pt1 h).IsHermitian := pt_isHermitian hh.1
  let s : ℂ := (1 / 9 : ℂ) * h.trace
  let U : Site := (1 / 3 : ℂ) • pt2 h - s • 1
  let W : Site := (1 / 3 : ℂ) • pt1 h - s • 1
  have hUtr : U.trace = 0 := by
    simp only [U, s, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_pt2, Matrix.trace_one,
      Fintype.card_fin]; ring
  have hWtr : W.trace = 0 := by
    simp only [W, s, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_pt1, Matrix.trace_one,
      Fintype.card_fin]; ring
  have htr_real : star s = s := by
    simp only [s, star_mul', trace_real_of_hermitian hh.1]; norm_num
  have hUh : U.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hU_pt.1.eq, Matrix.conjTranspose_one, htr_real]
    simp only [U, star_div₀, star_one, star_ofNat]
  have hWh : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hU_pt.2.eq, Matrix.conjTranspose_one, htr_real]
    simp only [W, star_div₀, star_one, star_ofNat]
  have hsum_eq : U + W = potential p := by
    have hst := congrArg siteTrace heq3
    rw [siteTrace_sum3, siteTrace_sum3] at hst
    have h0_pt2 : pt2 h0 = (3 : ℂ) • potential p := by
      ext x y
      have hterm : ∑ z : Fin 3, (c : ℂ) * (axis n x y * axis n z z) +
          ∑ z : Fin 3, potential p x y =
          (c : ℂ) * (axis n x y * (axis n).trace) + 3 * potential p x y := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp [Matrix.trace, Matrix.diag_apply]
      have : pt2 h0 x y = ∑ z : Fin 3, (c : ℂ) * (axis n x y * axis n z z) +
          ∑ z : Fin 3, potential p x y := by
        simp only [h0, pt2, Matrix.of_apply, Matrix.add_apply, hbond, Op.tensor_apply,
          Fin.prod_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Op.site, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Finset.sum_add_distrib,
          Matrix.one_apply_eq, mul_one]
      rw [this, hterm, axis_trace, mul_zero, mul_zero, zero_add]
      simp [Matrix.smul_apply]
    have h0_pt1 : pt1 h0 = 0 := by
      ext x y
      have hterm : ∑ z : Fin 3, (c : ℂ) * (axis n z z * axis n x y) +
          ∑ z : Fin 3, (if x = y then potential p z z else 0) =
          (c : ℂ) * ((axis n).trace * axis n x y) +
            (if x = y then (potential p).trace else 0) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        by_cases hxy : x = y <;> simp [hxy, Matrix.trace, Matrix.diag_apply]
      have : pt1 h0 x y = ∑ z : Fin 3, (c : ℂ) * (axis n z z * axis n x y) +
          ∑ z : Fin 3, (if x = y then potential p z z else 0) := by
        simp only [h0, pt1, Matrix.of_apply, Matrix.add_apply, hbond, Op.tensor_apply,
          Fin.prod_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Op.site, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Finset.sum_add_distrib,
          Matrix.one_apply]
        congr 1; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [this, hterm, axis_trace, potential_trace]
      simp
    have h0_tr : h0.trace = 0 := by
      change (bondDensity p + Op.site (potential p) 0).trace = 0
      rw [Matrix.trace_add, hbond, Matrix.trace_smul, trace_tensor_two, axis_trace,
        zero_mul, smul_zero, zero_add, site0_eq, trace_tensor_two, potential_trace, zero_mul]
    rw [h0_pt2, h0_pt1, h0_tr] at hst
    have hraw : (1 / 3 : ℂ) • pt2 h + (1 / 3 : ℂ) • pt1 h + s • 1 = potential p := by
      have : (1 / 3 : ℂ) • (3 : ℂ) • potential p + (1 / 3 : ℂ) • (0 : Site) +
          ((1 / 9 : ℂ) * 0) • (1 : Site) = potential p := by
        rw [smul_smul, show (1 / 3 : ℂ) * 3 = 1 by norm_num, one_smul, smul_zero, add_zero,
          mul_zero, zero_smul, add_zero]
      rw [this] at hst
      exact hst
    have h3s : (9 : ℂ) * s = 0 := by
      have t := congrArg Matrix.trace hraw
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_pt2, trace_pt1,
        Matrix.trace_one, Fintype.card_fin, potential_trace] at t
      change (1 / 3 : ℂ) * h.trace + (1 / 3 : ℂ) * h.trace + s * 3 = 0 at t
      dsimp only [s] at t ⊢
      linear_combination t
    have hs0 : s = 0 := by linear_combination h3s / 9
    simp only [U, W, hs0, zero_smul, sub_zero] at hraw ⊢
    simpa [add_zero] using hraw
  have hdecomp : h = (c : ℂ) • Op.tensor ![axis n, axis n] + Op.site U 0 + Op.site W 1 + s • 1 := by
    rw [← hstrict]
    ext a b
    simp only [strict2, U, W, s, Op.site, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    by_cases h0' : a 0 = b 0 <;> by_cases h1' : a 1 = b 1
    · have : a = b := funext fun i => by fin_cases i <;> assumption
      simp [this]; ring
    · have : a ≠ b := fun e => h1' (congrFun e 1)
      simp [this, h0', h1']
    · have : a ≠ b := fun e => h0' (congrFun e 0)
      simp [this, h0', h1']
    · have : a ≠ b := fun e => h0' (congrFun e 0)
      simp [this, h0', h1']
  exact ⟨U, W, s, hUh, hWh, hUtr, hWtr, hsum_eq, hdecomp⟩

/-! ### Spectral projectors of a unit dipole operator -/

private def lam : Fin 3 → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => -1

private def proj (A : Site) : Fin 3 → Site
  | 0 => (1 / 2 : ℂ) • (A * A + A)
  | 1 => 1 - A * A
  | 2 => (1 / 2 : ℂ) • (A * A - A)

private theorem proj_sum (A : Site) : proj A 0 + proj A 1 + proj A 2 = 1 := by
  ext i j; simp [proj]; ring

private theorem proj_herm {A : Site} (hA : A.IsHermitian) (α : Fin 3) : (proj A α).IsHermitian := by
  have h2 : (A * A).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq]
  fin_cases α
  · simp [proj, Matrix.IsHermitian, h2.eq, hA.eq]
  · simp [proj, Matrix.IsHermitian, h2.eq]
  · simp [proj, Matrix.IsHermitian, h2.eq, hA.eq]

private theorem proj_mul_proj {A : Site} (hc : A * A * A = A) (α β : Fin 3) :
    proj A α * proj A β = if α = β then proj A α else 0 := by
  have h4 : A * A * (A * A) = A * A := by
    calc A * A * (A * A) = (A * A * A) * A := by simp only [Matrix.mul_assoc]
      _ = A * A := by rw [hc]
  have h3 : A * (A * A) = A := by rw [← Matrix.mul_assoc, hc]
  fin_cases α <;> fin_cases β <;>
    (first | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)]) <;>
    simp only [proj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      hc, h3, h4, one_mul, mul_one] <;>
    ext i j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply] <;>
    ring

private theorem axis_mul_proj {A : Site} (hc : A * A * A = A) (α : Fin 3) :
    A * proj A α = lam α • proj A α := by
  have h3 : A * (A * A) = A := by rw [← Matrix.mul_assoc, hc]
  fin_cases α <;>
    simp only [proj, lam, mul_add, mul_sub, mul_smul_comm, mul_one, h3] <;>
    ext i j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    ring

private theorem proj_mul_axis {A : Site} (hc : A * A * A = A) (α : Fin 3) :
    proj A α * A = lam α • proj A α := by
  fin_cases α <;>
    simp only [proj, lam, add_mul, sub_mul, smul_mul_assoc, one_mul, hc] <;>
    ext i j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;>
    ring

private theorem proj0_trace {A : Site} (h1 : A.trace = 0) (h2 : (A * A).trace = 2) :
    (proj A 0).trace = 1 := by
  simp [proj, h1, h2]

private theorem commute_of_offdiag_zero {A X : Site} (hc : A * A * A = A)
    (hoff : ∀ α β : Fin 3, α ≠ β → proj A α * X * proj A β = 0) :
    Commute A X := by
  have hsplit : X = ∑ α : Fin 3, ∑ β : Fin 3, proj A α * X * proj A β := by
    calc X = (1 : Site) * X * 1 := by simp
      _ = (proj A 0 + proj A 1 + proj A 2) * X * (proj A 0 + proj A 1 + proj A 2) := by
            rw [proj_sum]
      _ = ∑ α : Fin 3, ∑ β : Fin 3, proj A α * X * proj A β := by
            simp only [Fin.sum_univ_three, add_mul, mul_add, Matrix.mul_assoc]; abel
  have hdiag : X = ∑ α : Fin 3, proj A α * X * proj A α := by
    calc X = ∑ α : Fin 3, ∑ β : Fin 3, proj A α * X * proj A β := hsplit
      _ = ∑ α : Fin 3, proj A α * X * proj A α :=
          Finset.sum_congr rfl fun α _ =>
            Finset.sum_eq_single α (fun β _ hne => hoff α β hne.symm)
              (fun h => absurd (Finset.mem_univ α) h)
  rw [Commute, SemiconjBy, hdiag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc A * (proj A α * X * proj A α)
      = (A * proj A α) * X * proj A α := by simp only [Matrix.mul_assoc]
    _ = lam α • (proj A α * X * proj A α) := by
          rw [axis_mul_proj hc, smul_mul_assoc, smul_mul_assoc]
    _ = proj A α * X * (proj A α * A) := by
          rw [proj_mul_axis hc, mul_smul_comm]
    _ = proj A α * X * proj A α * A := by simp only [Matrix.mul_assoc]

private theorem commute_proj0_of_commute_axis {A X : Site} (h : Commute A X) :
    Commute (proj A 0) X := by
  change (1 / 2 : ℂ) • (A * A + A) * X = X * ((1 / 2 : ℂ) • (A * A + A))
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, (h.mul_left h).eq, h.eq]

private theorem frobenius_zero {X : Site} (h : (X.conjTranspose * X).trace = 0) : X = 0 := by
  have hre : ∑ i : Fin 3, ∑ j : Fin 3, ((X j i).re ^ 2 + (X j i).im ^ 2) = 0 := by
    have := congrArg Complex.re h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Complex.zero_re, Complex.add_re, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at this ⊢
    linear_combination this
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by positivity).mp hre
  ext j i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp (h1 i (Finset.mem_univ _))
  have h3 := h2 j (Finset.mem_univ _)
  simp only [Matrix.zero_apply]
  exact Complex.ext
    (by simp only [Complex.zero_re]; nlinarith [sq_nonneg (X j i).re, sq_nonneg (X j i).im])
    (by simp only [Complex.zero_im]; nlinarith [sq_nonneg (X j i).re, sq_nonneg (X j i).im])

private theorem trace_proj_double_comm {A X : Site} (hA : A.IsHermitian) (hX : X.IsHermitian)
    (hAc : A * A * A = A) (α β : Fin 3) :
    ((proj A β * X * proj A α) * (A * (A * X - X * A) - (A * X - X * A) * A)).trace =
      (lam α - lam β) ^ 2 * ((proj A α * X * proj A β).conjTranspose *
        (proj A α * X * proj A β)).trace := by
  set Y : Site := A * (A * X - X * A) - (A * X - X * A) * A
  have hM_eq : proj A β * X * proj A α = (proj A α * X * proj A β).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, (proj_herm hA _).eq, hX.eq, Matrix.mul_assoc]
  have hact : proj A α * Y * proj A β = (lam α - lam β) ^ 2 • (proj A α * X * proj A β) := by
    have h1 : proj A α * (A * (A * X)) * proj A β = lam α ^ 2 • (proj A α * X * proj A β) := by
      simp only [← Matrix.mul_assoc, proj_mul_axis hAc, smul_mul_assoc, smul_smul, pow_two]
    have h2 : proj A α * (A * (X * A)) * proj A β = (lam α * lam β) • (proj A α * X * proj A β) := by
      calc proj A α * (A * (X * A)) * proj A β
          = ((proj A α * A) * X) * (A * proj A β) := by simp only [Matrix.mul_assoc]
        _ = (lam α * lam β) • (proj A α * X * proj A β) := by
              rw [proj_mul_axis hAc, axis_mul_proj hAc, smul_mul_assoc, smul_mul_assoc,
                mul_smul_comm, smul_smul]
    have h3 : proj A α * ((A * X) * A) * proj A β = (lam α * lam β) • (proj A α * X * proj A β) := by
      calc proj A α * ((A * X) * A) * proj A β
          = ((proj A α * A) * X) * (A * proj A β) := by simp only [Matrix.mul_assoc]
        _ = (lam α * lam β) • (proj A α * X * proj A β) := by
              rw [proj_mul_axis hAc, axis_mul_proj hAc, smul_mul_assoc, smul_mul_assoc,
                mul_smul_comm, smul_smul]
    have h4 : proj A α * ((X * A) * A) * proj A β = lam β ^ 2 • (proj A α * X * proj A β) := by
      calc proj A α * ((X * A) * A) * proj A β
          = proj A α * X * (A * (A * proj A β)) := by simp only [Matrix.mul_assoc]
        _ = lam β ^ 2 • (proj A α * X * proj A β) := by
              rw [axis_mul_proj hAc, mul_smul_comm, axis_mul_proj hAc, smul_smul,
                mul_smul_comm, pow_two]
    calc proj A α * Y * proj A β
        = proj A α * (A * (A * X)) * proj A β - proj A α * (A * (X * A)) * proj A β -
          (proj A α * ((A * X) * A) * proj A β - proj A α * ((X * A) * A) * proj A β) := by
            simp only [Y, mul_sub, sub_mul]
      _ = (lam α ^ 2 • (proj A α * X * proj A β) - (lam α * lam β) • (proj A α * X * proj A β)) -
          ((lam α * lam β) • (proj A α * X * proj A β) - lam β ^ 2 • (proj A α * X * proj A β)) := by
            rw [h1, h2, h3, h4]
      _ = (lam α - lam β) ^ 2 • (proj A α * X * proj A β) := by
            ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  calc (proj A β * X * proj A α * Y).trace
      = (proj A β * (proj A β * X * proj A α * Y)).trace := by
          have hp : proj A β * proj A β = proj A β := by rw [proj_mul_proj hAc, ite_eq_left rfl]
          calc (proj A β * X * proj A α * Y).trace
              = ((proj A β * proj A β) * X * proj A α * Y).trace := by rw [hp]
            _ = (proj A β * (proj A β * X * proj A α * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = ((proj A β * X * proj A α * Y) * proj A β).trace := Matrix.trace_mul_comm _ _
    _ = ((proj A β * X * (proj A α * proj A α)) * Y * proj A β).trace := by
          rw [proj_mul_proj hAc, ite_eq_left rfl]
    _ = (proj A β * X * proj A α * (proj A α * Y * proj A β)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (lam α - lam β) ^ 2 * (proj A β * X * proj A α * (proj A α * X * proj A β)).trace := by
          rw [hact, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    _ = _ := by rw [hM_eq]

/-! ### Trace vanishing on `rightBond K - leftBond K` -/

private theorem bond_span_tensor (K : Bond) :
    K ∈ Submodule.span ℂ (Set.range fun p : Site × Site => Op.tensor ![p.1, p.2]) := by
  let E (i j : Fin 3) : Site := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
  have eq : K = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      K ![i, k] ![j, l] • Op.tensor ![E i j, E k l] := by
    ext s t
    have hs : s = ![s 0, s 1] := funext fun r => by fin_cases r <;> rfl
    have ht : t = ![t 0, t 1] := funext fun r => by fin_cases r <;> rfl
    rw [hs, ht]
    simp only [E, Op.tensor_apply, Fin.prod_univ_two, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (s 0)]
    · rw [Finset.sum_eq_single (t 0)]
      · rw [Finset.sum_eq_single (s 1)]
        · rw [Finset.sum_eq_single (t 1)]
          · simp
          · intro l _ hl; simp [hl.symm]
          · simp
        · intro k _ hk; simp [hk.symm]
        · simp
      · intro j _ hj; simp [hj.symm]
      · simp
    · intro i _ hi; simp [hi.symm]
    · simp
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(E i j, E k l), rfl⟩)

private theorem trace_probe1_diff {A M : Site} (hA : A.trace = 0) (K : Bond) :
    (Op.tensor ![A, M, A] * (rightBond K - leftBond K)).trace = 0 := by
  have hK := bond_span_tensor K
  induction hK using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨⟨X, Y⟩, rfl⟩ := hB
    rw [rightBond_tensor, leftBond_tensor, mul_sub, Matrix.trace_sub, tensor3_mul, tensor3_mul,
      trace_tensor_three, trace_tensor_three]
    simp [mul_one, hA]
  | zero => simp [leftBond_zero, rightBond_zero]
  | add x y _ _ ha hb =>
    rw [rightBond_add, leftBond_add,
      show rightBond x + rightBond y - (leftBond x + leftBond y) =
        (rightBond x - leftBond x) + (rightBond y - leftBond y) by abel,
      mul_add, Matrix.trace_add, ha, hb, add_zero]
  | smul c x _ ha =>
    rw [rightBond_smul, leftBond_smul, ← smul_sub, mul_smul_comm, Matrix.trace_smul, ha, smul_zero]

private theorem trace_probe2_diff {Q N : Site} (hQ : Q.trace = 0) (hN : N.trace = 0) (K : Bond) :
    ((Op.tensor ![Q, N, 1] + Op.tensor ![1, Q, N]) * (rightBond K - leftBond K)).trace = 0 := by
  have hK := bond_span_tensor K
  induction hK using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨⟨X, Y⟩, rfl⟩ := hB
    rw [rightBond_tensor, leftBond_tensor, add_mul, mul_sub, mul_sub, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_sub, tensor3_mul, tensor3_mul, tensor3_mul, tensor3_mul,
      trace_tensor_three, trace_tensor_three, trace_tensor_three, trace_tensor_three]
    simp [mul_one, one_mul, hQ, hN]; ring
  | zero => simp [leftBond_zero, rightBond_zero]
  | add x y _ _ ha hb =>
    rw [rightBond_add, leftBond_add,
      show rightBond x + rightBond y - (leftBond x + leftBond y) =
        (rightBond x - leftBond x) + (rightBond y - leftBond y) by abel,
      mul_add, Matrix.trace_add, ha, hb, add_zero]
  | smul c x _ ha =>
    rw [rightBond_smul, leftBond_smul, ← smul_sub, mul_smul_comm, Matrix.trace_smul, ha, smul_zero]

/-! ### Clean pure-tensor expansion of the Reshetikhin double commutator -/

private theorem lie_tensor_mid (X Y1 Y2 Z : Site) :
    ⁅Op.tensor ![X, Y1, Z], Op.tensor ![X, Y2, Z]⁆ =
      Op.tensor ![X * X, Y1 * Y2 - Y2 * Y1, Z * Z] := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]; ring

private theorem lie_tensor_lr (X Y1 Y2 Z : Site) :
    ⁅Op.tensor ![X, Y1, 1], Op.tensor ![1, Y2, Z]⁆ =
      Op.tensor ![X, Y1 * Y2 - Y2 * Y1, Z] := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]; ring

private theorem lie_tensor_rl (X Y1 Y2 Z : Site) :
    ⁅Op.tensor ![1, Y1, Z], Op.tensor ![X, Y2, 1]⁆ =
      Op.tensor ![X, Y1 * Y2 - Y2 * Y1, Z] := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]; ring

private theorem lie_tensor_left (X1 X2 Y : Site) :
    ⁅Op.tensor ![X1, 1, 1], Op.tensor ![X2, Y, 1]⁆ =
      Op.tensor ![X1 * X2 - X2 * X1, Y, 1] := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]; ring

private theorem lie_tensor_right (Y Z1 Z2 : Site) :
    ⁅Op.tensor ![1, 1, Z1], Op.tensor ![1, Y, Z2]⁆ =
      Op.tensor ![1, Y, Z1 * Z2 - Z2 * Z1] := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]; ring

private theorem lie_tensor_mid1 (X Y1 Y2 Z : Site) :
    ⁅Op.tensor ![1, Y1, 1], Op.tensor ![X, Y2, Z]⁆ =
      Op.tensor ![X, Y1 * Y2 - Y2 * Y1, Z] := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]; ring

private theorem lie_tensor_disj_l (X Y Z : Site) :
    ⁅Op.tensor ![X, 1, 1], Op.tensor ![1, Y, Z]⁆ = 0 := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]

private theorem lie_tensor_disj_r (X Y Z : Site) :
    ⁅Op.tensor ![1, 1, Z], Op.tensor ![X, Y, 1]⁆ = 0 := by
  rw [Ring.lie_def, tensor3_mul, tensor3_mul]
  ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]

private theorem lie_tensor_self (X Y Z : Site) :
    ⁅Op.tensor ![X, Y, Z], Op.tensor ![X, Y, Z]⁆ = 0 := by
  rw [Ring.lie_def, sub_self]

private theorem lie_tensor_split (A U W : Site) (c : ℂ) :
    let h0 : Bond := c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]
    ⁅leftBond h0, rightBond h0⁆ =
      c • Op.tensor ![A, A * U - U * A, 1] +
      c • Op.tensor ![1, W * A - A * W, A] +
      Op.tensor ![1, W * U - U * W, 1] := by
  intro h0
  rw [show leftBond h0 = c • Op.tensor ![A, A, 1] + Op.tensor ![U, 1, 1] + Op.tensor ![1, W, 1] by
        simp only [h0, leftBond_add, leftBond_smul, leftBond_tensor],
      show rightBond h0 = c • Op.tensor ![1, A, A] + Op.tensor ![1, U, 1] + Op.tensor ![1, 1, W] by
        simp only [h0, rightBond_add, rightBond_smul, rightBond_tensor]]
  have hz : Op.tensor ![A, (0 : Site), A] = 0 := by
    ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]
  have hl1 : ⁅Op.tensor ![U, 1, 1], Op.tensor ![1, U, 1]⁆ = 0 := lie_tensor_disj_l U U 1
  have hl2 : ⁅Op.tensor ![1, W, 1], Op.tensor ![1, 1, W]⁆ = 0 := by
    rw [Ring.lie_def, tensor3_mul, tensor3_mul]
    ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]
  have hl3 : ⁅Op.tensor ![U, 1, 1], Op.tensor ![1, A, A]⁆ = 0 := lie_tensor_disj_l U A A
  have hl4 : ⁅Op.tensor ![U, 1, 1], Op.tensor ![1, 1, W]⁆ = 0 := lie_tensor_disj_l U 1 W
  have hl5 : ⁅Op.tensor ![A, A, 1], Op.tensor ![1, 1, W]⁆ = 0 := by
    rw [Ring.lie_def, tensor3_mul, tensor3_mul]
    ext s t; simp [Op.tensor_apply, Fin.prod_univ_three]
  simp only [add_lie, lie_add, smul_lie, lie_smul,
    lie_tensor_lr, hl1, hl2, hl3, hl4, hl5,
    sub_self, hz, smul_zero, add_zero, zero_add]
  abel

private theorem double_lie_tensor_split (A U W : Site) (c : ℂ) :
    let h0 : Bond := c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]
    let K1 : Site := A * U - U * A
    let K2 : Site := W * A - A * W
    let K3 : Site := W * U - U * W
    ⁅leftBond h0 + rightBond h0, ⁅leftBond h0, rightBond h0⁆⁆ =
      (c * c) • Op.tensor ![A * A, A * K1 - K1 * A, 1] +
      (c * c) • Op.tensor ![A, A * K2 - K2 * A, A] +
      c • Op.tensor ![A, A * K3 - K3 * A, 1] +
      (c * c) • Op.tensor ![A, A * K1 - K1 * A, A] +
      (c * c) • Op.tensor ![1, A * K2 - K2 * A, A * A] +
      c • Op.tensor ![1, A * K3 - K3 * A, A] +
      c • Op.tensor ![U * A - A * U, K1, 1] +
      c • Op.tensor ![A, (U + W) * K1 - K1 * (U + W), 1] +
      c • Op.tensor ![1, (U + W) * K2 - K2 * (U + W), A] +
      Op.tensor ![1, (U + W) * K3 - K3 * (U + W), 1] +
      c • Op.tensor ![1, K2, W * A - A * W] := by
  intro h0 K1 K2 K3
  rw [lie_tensor_split A U W c]
  have hL : leftBond h0 + rightBond h0 =
      c • Op.tensor ![A, A, 1] + c • Op.tensor ![1, A, A] +
      Op.tensor ![U, 1, 1] + Op.tensor ![1, U + W, 1] + Op.tensor ![1, 1, W] := by
    simp only [h0, leftBond_add, rightBond_add, leftBond_smul, rightBond_smul,
      leftBond_tensor, rightBond_tensor]
    ext s t
    simp only [Op.tensor_apply, Fin.prod_univ_three, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hL]
  change ⁅c • Op.tensor ![A, A, 1] + c • Op.tensor ![1, A, A] +
      Op.tensor ![U, 1, 1] + Op.tensor ![1, U + W, 1] + Op.tensor ![1, 1, W],
      c • Op.tensor ![A, K1, 1] + c • Op.tensor ![1, K2, A] + Op.tensor ![1, K3, 1]⁆ = _
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  rw [lie_tensor_mid A A K1 1, lie_tensor_lr A A K2 A, lie_tensor_lr A A K3 1,
      lie_tensor_rl A A K1 A, lie_tensor_mid 1 A K2 A, lie_tensor_rl 1 A K3 A,
      lie_tensor_left U A K1, lie_tensor_disj_l U K2 A, lie_tensor_disj_l U K3 1,
      lie_tensor_mid1 A (U + W) K1 1, lie_tensor_mid1 1 (U + W) K2 A,
      lie_tensor_mid1 1 (U + W) K3 1,
      lie_tensor_disj_r A K1 W, lie_tensor_right K2 W A, lie_tensor_disj_r 1 K3 W]
  simp only [one_mul, add_zero, smul_add, smul_smul]
  abel

/-! ### Step 1 and Step 2 trace obstructions -/

private theorem lam_sub_ne {α β : Fin 3} (hne : α ≠ β) : lam α - lam β ≠ 0 := by
  fin_cases α <;> fin_cases β <;> first | exact absurd rfl hne | norm_num [lam]

private theorem localIdentity_add_scalar (h0 : Bond) (s : ℂ) (K : Bond)
    (hId : LocalIdentity (h0 + s • 1) K) : LocalIdentity h0 K := by
  have hl1 : leftBond (1 : Bond) = (1 : Triple) := Op.embed_one _
  have hr1 : rightBond (1 : Bond) = (1 : Triple) := Op.embed_one _
  have h1l : ∀ X : Triple, ⁅(1 : Triple), X⁆ = 0 := fun X => by rw [Ring.lie_def, one_mul, mul_one, sub_self]
  have h1r : ∀ X : Triple, ⁅X, (1 : Triple)⁆ = 0 := fun X => by rw [Ring.lie_def, one_mul, mul_one, sub_self]
  unfold LocalIdentity at hId ⊢
  rw [leftBond_add, rightBond_add, leftBond_smul, rightBond_smul, hl1, hr1] at hId
  simpa only [add_lie, lie_add, smul_lie, lie_smul, h1l, h1r, smul_zero, add_zero, zero_add] using hId

private theorem step1_commute_diff {A U W : Site} {c : ℂ} (hc : c ≠ 0)
    (hA : A.IsHermitian) (hAt : A.trace = 0) (hA2 : (A * A).trace = 2) (hAc : A * A * A = A)
    (hUh : U.IsHermitian) (hWh : W.IsHermitian)
    {K : Bond}
    (hId : LocalIdentity (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]) K) :
    Commute A (U - W) := by
  apply commute_of_offdiag_zero hAc
  intro α β hne
  let D : Site := U - W
  let M : Site := proj A β * D * proj A α
  have h0 : (Op.tensor ![A, M, A] *
      ⁅leftBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]) +
       rightBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]),
       ⁅leftBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]),
        rightBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W])⁆⁆).trace = 0 := by
    rw [hId]; exact trace_probe1_diff hAt K
  rw [double_lie_tensor_split A U W c] at h0
  simp only [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    tensor3_mul, trace_tensor_three, mul_one, hAt, hA2, zero_mul, mul_zero,
    add_zero, zero_add] at h0
  have hcomb :
      (M * (A * (W * A - A * W) - (W * A - A * W) * A)).trace +
      (M * (A * (A * U - U * A) - (A * U - U * A) * A)).trace =
      (M * (A * (A * D - D * A) - (A * D - D * A) * A)).trace := by
    rw [← Matrix.trace_add, ← mul_add]
    congr 2; dsimp only [D]
    simp only [mul_sub, sub_mul]; abel
  have hscaled : 4 * c ^ 2 * (M * (A * (A * D - D * A) - (A * D - D * A) * A)).trace = 0 := by
    rw [← hcomb]; linear_combination h0
  rw [trace_proj_double_comm hA (hUh.sub hWh) hAc α β] at hscaled
  have hlam : lam α - lam β ≠ 0 := lam_sub_ne hne
  have hcoef : 4 * c ^ 2 * (lam α - lam β) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) (pow_ne_zero 2 hlam)
  exact frobenius_zero ((mul_eq_zero.mp (by linear_combination hscaled)).resolve_left hcoef)

private theorem step2_commute_sum {A U W : Site} {c : ℂ} (hc : c ≠ 0)
    (hA : A.IsHermitian) (hAt : A.trace = 0) (hA2 : (A * A).trace = 2) (hAc : A * A * A = A)
    (hUh : U.IsHermitian) (hWh : W.IsHermitian) (hdiff : Commute A (U - W))
    {K : Bond}
    (hId : LocalIdentity (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]) K) :
    Commute A (U + W) := by
  apply commute_of_offdiag_zero hAc
  intro α β hne
  let V : Site := U + W
  let Q : Site := A * A - (2 / 3 : ℂ) • 1
  let N : Site := proj A β * V * proj A α
  have hQtr : Q.trace = 0 := by simp [Q, hA2]
  have hNtr : N.trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, proj_mul_proj hAc, ite_eq_right hne, zero_mul,
      Matrix.trace_zero]
  have hQA : (Q * A).trace = 0 := by simp [Q, sub_mul, hAc, hAt]
  have hQA2 : (Q * (A * A)).trace = 2 / 3 := by
    have h4 : A * A * (A * A) = A * A := by
      calc A * A * (A * A) = (A * A * A) * A := by simp only [Matrix.mul_assoc]
        _ = A * A := by rw [hAc]
    simp [Q, sub_mul, h4, hA2]; norm_num
  have hNA : (N * A).trace = 0 := by
    dsimp only [N]
    rw [Matrix.mul_assoc, proj_mul_axis hAc, mul_smul_comm, Matrix.trace_smul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, proj_mul_proj hAc, ite_eq_right hne, zero_mul,
      Matrix.trace_zero, smul_zero]
  have hNA2 : (N * (A * A)).trace = 0 := by
    dsimp only [N]
    rw [Matrix.mul_assoc, show proj A α * (A * A) = (lam α ^ 2) • proj A α by
          rw [← Matrix.mul_assoc, proj_mul_axis hAc, smul_mul_assoc, proj_mul_axis hAc,
            smul_smul, pow_two],
        mul_smul_comm, Matrix.trace_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        proj_mul_proj hAc, ite_eq_right hne, zero_mul, Matrix.trace_zero, smul_zero]
  have hQ_comm : ∀ X : Site, (Q * (X * A - A * X)).trace = 0 := fun X => by
    have hAQ : A * Q = Q * A := by
      simp [Q, mul_sub, sub_mul, hAc, ← Matrix.mul_assoc]
    rw [mul_sub, Matrix.trace_sub,
      show Q * (X * A) = (Q * X) * A from (Matrix.mul_assoc _ _ _).symm,
      Matrix.trace_mul_comm (Q * X) A, ← Matrix.mul_assoc, hAQ, Matrix.mul_assoc]
    ring
  have hU_eq : U = (1 / 2 : ℂ) • (V + (U - W)) := by ext i j; simp [V]; ring
  have hW_eq : W = (1 / 2 : ℂ) • (V - (U - W)) := by ext i j; simp [V]; ring
  have hAU : A * U - U * A = (1 / 2 : ℂ) • (A * V - V * A) := by
    rw [hU_eq, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hdiff.eq]
    ext i j; simp; ring
  have hWA : W * A - A * W = -((1 / 2 : ℂ) • (A * V - V * A)) := by
    rw [hW_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hdiff.eq]
    ext i j; simp; ring
  have h0 : ((Op.tensor ![Q, N, 1] + Op.tensor ![1, Q, N]) *
      ⁅leftBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]) +
       rightBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]),
       ⁅leftBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W]),
        rightBond (c • Op.tensor ![A, A] + Op.tensor ![U, 1] + Op.tensor ![1, W])⁆⁆).trace = 0 := by
    rw [hId]; exact trace_probe2_diff hQtr hNtr K
  rw [add_mul, Matrix.trace_add, double_lie_tensor_split A U W c] at h0
  have hfirst :
      (Op.tensor ![Q, N, 1] *
        ((c * c) • Op.tensor ![A * A, A * (A * U - U * A) - (A * U - U * A) * A, 1] +
        (c * c) • Op.tensor ![A, A * (W * A - A * W) - (W * A - A * W) * A, A] +
        c • Op.tensor ![A, A * (W * U - U * W) - (W * U - U * W) * A, 1] +
        (c * c) • Op.tensor ![A, A * (A * U - U * A) - (A * U - U * A) * A, A] +
        (c * c) • Op.tensor ![1, A * (W * A - A * W) - (W * A - A * W) * A, A * A] +
        c • Op.tensor ![1, A * (W * U - U * W) - (W * U - U * W) * A, A] +
        c • Op.tensor ![U * A - A * U, A * U - U * A, 1] +
        c • Op.tensor ![A, (U + W) * (A * U - U * A) - (A * U - U * A) * (U + W), 1] +
        c • Op.tensor ![1, (U + W) * (W * A - A * W) - (W * A - A * W) * (U + W), A] +
        Op.tensor ![1, (U + W) * (W * U - U * W) - (W * U - U * W) * (U + W), 1] +
        c • Op.tensor ![1, W * A - A * W, W * A - A * W])).trace =
      c ^ 2 * (N * (A * (A * V - V * A) - (A * V - V * A) * A)).trace := by
    simp only [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      tensor3_mul, trace_tensor_three, mul_one, one_mul, Matrix.trace_one, Fintype.card_fin,
      hAt, hQtr, hQA, hQA2, hQ_comm U, zero_mul, mul_zero, add_zero]
    rw [hAU, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, Matrix.trace_smul,
      smul_eq_mul]
    ring
  have hsecond :
      (Op.tensor ![1, Q, N] *
        ((c * c) • Op.tensor ![A * A, A * (A * U - U * A) - (A * U - U * A) * A, 1] +
        (c * c) • Op.tensor ![A, A * (W * A - A * W) - (W * A - A * W) * A, A] +
        c • Op.tensor ![A, A * (W * U - U * W) - (W * U - U * W) * A, 1] +
        (c * c) • Op.tensor ![A, A * (A * U - U * A) - (A * U - U * A) * A, A] +
        (c * c) • Op.tensor ![1, A * (W * A - A * W) - (W * A - A * W) * A, A * A] +
        c • Op.tensor ![1, A * (W * U - U * W) - (W * U - U * W) * A, A] +
        c • Op.tensor ![U * A - A * U, A * U - U * A, 1] +
        c • Op.tensor ![A, (U + W) * (A * U - U * A) - (A * U - U * A) * (U + W), 1] +
        c • Op.tensor ![1, (U + W) * (W * A - A * W) - (W * A - A * W) * (U + W), A] +
        Op.tensor ![1, (U + W) * (W * U - U * W) - (W * U - U * W) * (U + W), 1] +
        c • Op.tensor ![1, W * A - A * W, W * A - A * W])).trace = 0 := by
    have hQK2 : (Q * (W * A - A * W)).trace = 0 := by
      rw [hWA, mul_neg, Matrix.trace_neg, mul_smul_comm, Matrix.trace_smul,
        show A * V - V * A = -(V * A - A * V) by abel, mul_neg, Matrix.trace_neg, hQ_comm V]
      simp
    simp only [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      tensor3_mul, trace_tensor_three, mul_one, one_mul, hAt, hNtr, hNA, hNA2, hQK2,
      zero_mul, mul_zero, add_zero]
  rw [hfirst, hsecond, add_zero, trace_proj_double_comm hA (hUh.add hWh) hAc α β] at h0
  have hlam : lam α - lam β ≠ 0 := lam_sub_ne hne
  have hcoef : c ^ 2 * (lam α - lam β) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hlam)
  exact frobenius_zero ((mul_eq_zero.mp (by linear_combination h0)).resolve_left hcoef)

/-! ### Nonemptiness witness -/

private def witnessParam : Parameters where
  K a b := if a = 2 ∧ b = 2 then 1 else 0
  v a := if a = 0 then 1 else 0

private theorem witness_mem : rankOneNoCommonProjector witnessParam := by
  refine ⟨1, fun a => if a = 2 then 1 else 0, one_ne_zero, ?_, ?_, ?_, ?_⟩
  · intro a ha; fin_cases a <;> simp_all
  · simp
  · intro a b; fin_cases a <;> fin_cases b <;> simp [witnessParam]
  · rintro ⟨P, hPh, hPid, hP0, hP1, hPA, hPV⟩
    have hA : axis (fun a => if a = 2 then 1 else 0) = Spin.sz 2 := by
      simp [axis, Fin.sum_univ_eight, generator]
    have hV : potential witnessParam = Spin.sx 2 := by
      simp [potential, witnessParam, Fin.sum_univ_eight, generator]
    rw [hA] at hPA; rw [hV] at hPV
    have hdiag : ∀ i j : Fin 3, i ≠ j → P i j = 0 := by
      intro i j hij
      have e := congrArg (fun M : Site => M i j) hPA.eq
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Spin.sz, Matrix.diagonal_apply] at e ⊢ <;>
        try contradiction
      · exact e.symm
      · linear_combination -e / 2
      · exact e
      · exact e
      · linear_combination e / 2
      · exact e
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hc_ne : ((2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hs2
    have heq01 : P 0 0 = P 1 1 := by
      have e := congrArg (fun M : Site => M 0 1) hPV.eq
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Spin.sx, Spin.lowering_apply, Spin.raising,
        Spin.Level, hdiag 0 1 (by decide), hdiag 0 2 (by decide), hdiag 1 0 (by decide),
        hdiag 1 2 (by decide), hdiag 2 0 (by decide), hdiag 2 1 (by decide)] at e
      exact mul_right_cancel₀ hc_ne (by linear_combination e)
    have heq12 : P 1 1 = P 2 2 := by
      have e := congrArg (fun M : Site => M 1 2) hPV.eq
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Spin.sx, Spin.lowering_apply, Spin.raising,
        Spin.Level, hdiag 0 1 (by decide), hdiag 0 2 (by decide), hdiag 1 0 (by decide),
        hdiag 1 2 (by decide), hdiag 2 0 (by decide), hdiag 2 1 (by decide)] at e
      exact mul_right_cancel₀ hc_ne (by linear_combination e)
    have hidem : P 0 0 * P 0 0 = P 0 0 := by
      have e := congrArg (fun M : Site => M 0 0) hPid
      rw [Matrix.mul_apply, Fin.sum_univ_three, hdiag 0 1 (by decide), hdiag 0 2 (by decide)] at e
      simpa using e
    rcases mul_eq_zero.mp (by linear_combination hidem : P 0 0 * (P 0 0 - 1) = 0) with hz | ho
    · apply hP0; ext i j
      by_cases h : i = j
      · subst h; fin_cases i <;> simp [← heq12, ← heq01, hz]
      · exact hdiag i j h
    · have h1 : P 0 0 = 1 := sub_eq_zero.mp ho
      apply hP1; ext i j
      by_cases h : i = j
      · subst h; fin_cases i <;> simp [← heq12, ← heq01, h1]
      · simp [hdiag i j h, Matrix.one_apply_ne h]

private theorem generates (p : Parameters) :
    IsBondDensity (periodic.family p) (bondDensity p + Op.site (potential p) 0) := by
  refine ⟨(bondDensity_isHermitian p).add ?_, fun N _ hN => bond_sum_eq_ham p hN⟩
  rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
  congr 1; funext i
  by_cases h : i = 0 <;> simp [Function.update, h, (potential_isHermitian p).eq]

end

/-- On `rankOneNoCommonProjector`, no periodic bond density satisfies the Reshetikhin local
identity: two basis-free trace projections force `[S^n, U - W] = 0` and `[S^n, V] = 0`, producing
the common spectral projector `((S^n)² + S^n) / 2`. -/
public theorem periodicRankOneNoCommonProjector :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.rankOneNoCommonProjector where
  nonempty := ⟨witnessParam, witness_mem⟩
  applicable p _ :=
    ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, _, generates p⟩
  satisfies p hp := by
    obtain ⟨c, n, hc, hn3, hnorm, hK, hno⟩ := hp
    rintro ⟨h, hh, K2, hId⟩
    obtain ⟨U, W, s, hUh, hWh, -, -, hUV, hdecomp⟩ := decompose_density hK hh
    have hId0 : LocalIdentity
        ((c : ℂ) • Op.tensor ![axis n, axis n] + Op.tensor ![U, 1] + Op.tensor ![1, W]) K2 := by
      have eq : h = ((c : ℂ) • Op.tensor ![axis n, axis n] + Op.tensor ![U, 1] + Op.tensor ![1, W]) +
          s • (1 : Bond) := by rw [hdecomp, site0_eq, site1_eq]
      rw [eq] at hId
      exact localIdentity_add_scalar _ s K2 hId
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hAh := axis_isHermitian n
    have hAt := axis_trace n
    have hA2 := axis_sq_trace hn3 hnorm
    have hAc := axis_cube hn3 hnorm
    have hdiff := step1_commute_diff hc' hAh hAt hA2 hAc hUh hWh hId0
    have hsum := step2_commute_sum hc' hAh hAt hA2 hAc hUh hWh hdiff hId0
    rw [hUV] at hsum
    have hP0h := proj_herm hAh 0
    have hP0id : proj (axis n) 0 * proj (axis n) 0 = proj (axis n) 0 := by
      simpa using proj_mul_proj hAc 0 0
    have hP0tr := proj0_trace hAt hA2
    have hP0ne0 : proj (axis n) 0 ≠ 0 := fun hz => by
      rw [hz, Matrix.trace_zero] at hP0tr; norm_num at hP0tr
    have hP0ne1 : proj (axis n) 0 ≠ 1 := fun ho => by
      rw [ho, Matrix.trace_one, Fintype.card_fin] at hP0tr; norm_num at hP0tr
    have hPA : Commute (proj (axis n) 0) (axis n) :=
      commute_proj0_of_commute_axis (Commute.refl _)
    have hPV : Commute (proj (axis n) 0) (potential p) :=
      commute_proj0_of_commute_axis hsum
    exact hno ⟨proj (axis n) 0, hP0h, hP0id, hP0ne0, hP0ne1, hPA, hPV⟩

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
