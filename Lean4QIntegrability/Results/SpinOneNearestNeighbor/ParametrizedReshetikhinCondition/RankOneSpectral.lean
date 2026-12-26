module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.RankOneAlgebra
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spectral diagonalization of a spin-one dipole axis, `N = 3` periodic bond-density
decomposition, and differentiation into the closed telescoping subspace `Vtel`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.ParametrizedReshetikhinCondition (LocalIdentity)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section

def Zdiag : Site := Matrix.diagonal ![1, 0, -1]
def Qdiag : Site := Matrix.diagonal ![1, -2, 1]

def zval : Fin 3 → ℂ := ![1, 0, -1]
def qval : Fin 3 → ℂ := ![1, -2, 1]

/-! ### Generator, dipole, and projector identities -/

theorem sqrt_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem generator_trace (a : Fin 8) : (generator a).trace = 0 := by
  fin_cases a <;>
    norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, generator, Spin.sx, Spin.sy,
      Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.smul_apply,
      Matrix.diagonal_apply]

theorem potential_trace (p : Parameters) : (potential p).trace = 0 := by
  rw [potential, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [Matrix.trace_smul, generator_trace, smul_zero]

theorem potential_isHermitian (p : Parameters) : (potential p).IsHermitian := by
  rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian a).eq, Complex.star_def,
      Complex.conj_ofReal]

theorem axis_isHermitian (n : Fin 8 → ℝ) : (axis n).IsHermitian := by
  rw [Matrix.IsHermitian, axis, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian a).eq, Complex.star_def,
      Complex.conj_ofReal]

theorem axis_trace (n : Fin 8 → ℝ) : (axis n).trace = 0 := by
  rw [axis, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [Matrix.trace_smul, generator_trace, smul_zero]

theorem Zdiag_trace : Zdiag.trace = 0 := by
  norm_num [Zdiag, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]

theorem Qdiag_trace : Qdiag.trace = 0 := by
  norm_num [Qdiag, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]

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

/-! ### Explicit unitary diagonalization of `axis n` -/

private theorem exists_unit_col_of_proj (P : Site) (hH : P.IsHermitian) (hP : P * P = P)
    (htr : P.trace = 1) :
    ∃ (i : Fin 3) (α : ℝ), α ≠ 0 ∧ (α : ℂ) * (α : ℂ) * P i i = 1 := by
  have hex : ∃ i : Fin 3, P i i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : P.trace = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, hall]
    rw [h0] at htr
    exact zero_ne_one htr
  obtain ⟨i, hi⟩ := hex
  have hdiag : P i i = ∑ r : Fin 3, star (P r i) * P r i := by
    have hmul : P.conjTranspose * P = P := by rw [hH.eq, hP]
    have h := congrArg (fun M : Site => M i i) hmul.symm
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have him : (P i i).im = 0 := by
    rw [hdiag, Complex.im_sum]
    exact Finset.sum_eq_zero fun r _ => by
      simp [Complex.mul_im]; ring
  have hre_nonneg : 0 ≤ (P i i).re := by
    rw [hdiag, Complex.re_sum]
    refine Finset.sum_nonneg fun r _ => ?_
    have : (star (P r i) * P r i).re = (P r i).re ^ 2 + (P r i).im ^ 2 := by
      simp [Complex.mul_re]; ring
    rw [this]; positivity
  have hre_ne : (P i i).re ≠ 0 := by
    intro hr
    apply hi
    exact Complex.ext hr him
  have hre_pos : 0 < (P i i).re := lt_of_le_of_ne hre_nonneg (Ne.symm hre_ne)
  let α : ℝ := (Real.sqrt (P i i).re)⁻¹
  have hsq : Real.sqrt (P i i).re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hre_pos)
  refine ⟨i, α, inv_ne_zero hsq, ?_⟩
  have hPeq : P i i = ((P i i).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hPeq]
  have hreal : α * α * (P i i).re = 1 := by
    dsimp only [α]
    rw [← sq, inv_pow, Real.sq_sqrt (le_of_lt hre_pos), inv_mul_cancel₀ hre_ne]
  exact_mod_cast hreal

theorem exists_unitary_diag_axis {n : Fin 8 → ℝ}
    (hn3 : ∀ a : Fin 8, 3 ≤ a.val → n a = 0)
    (hnorm : (∑ a : Fin 8, n a ^ 2) = 1) :
    ∃ U : Site, U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      U.conjTranspose * axis n * U = Zdiag := by
  let A : Site := axis n
  have hA : A.IsHermitian := axis_isHermitian n
  have hA3 : A * A * A = A := axis_cube hn3 hnorm
  have hA3' : A * (A * A) = A := by rw [← Matrix.mul_assoc, hA3]
  have hA4 : A * (A * (A * A)) = A * A := by rw [hA3']
  have hAtr : A.trace = 0 := axis_trace n
  have hA2tr : (A * A).trace = 2 := axis_sq_trace hn3 hnorm
  let P0 : Site := (1 / 2 : ℂ) • (A * A + A)
  let P1 : Site := 1 - A * A
  let P2 : Site := (1 / 2 : ℂ) • (A * A - A)
  have hA2H : (A * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq]
  have hP0H : P0.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [P0, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hA2H.eq, hA.eq,
      star_div₀, star_one, star_ofNat]
  have hP1H : P1.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [P1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA2H.eq]
  have hP2H : P2.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [P2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hA2H.eq, hA.eq,
      star_div₀, star_one, star_ofNat]
  have hP00 : P0 * P0 = P0 := by
    simp only [P0, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.mul_assoc, hA3']
    module
  have hP11 : P1 * P1 = P1 := by
    simp only [P1, sub_mul, mul_sub, mul_one, one_mul, Matrix.mul_assoc, hA4]
    module
  have hP22 : P2 * P2 = P2 := by
    simp only [P2, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, Matrix.mul_assoc, hA3']
    module
  have hP01 : P0 * P1 = 0 := by
    simp only [P0, P1, smul_mul_assoc, mul_sub, add_mul, mul_one, Matrix.mul_assoc, hA3']
    module
  have hP10 : P1 * P0 = 0 := by
    simp only [P0, P1, mul_smul_comm, sub_mul, mul_add, one_mul, Matrix.mul_assoc, hA3']
    module
  have hP02 : P0 * P2 = 0 := by
    simp only [P0, P2, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, Matrix.mul_assoc, hA3']
    module
  have hP20 : P2 * P0 = 0 := by
    simp only [P0, P2, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, Matrix.mul_assoc, hA3']
    module
  have hP12 : P1 * P2 = 0 := by
    simp only [P1, P2, mul_smul_comm, sub_mul, mul_sub, one_mul, Matrix.mul_assoc, hA3']
    module
  have hP21 : P2 * P1 = 0 := by
    simp only [P1, P2, smul_mul_assoc, mul_sub, sub_mul, mul_one, Matrix.mul_assoc, hA3']
    module
  have hAP0 : A * P0 = P0 := by
    simp only [P0, mul_smul_comm, mul_add, hA3']; module
  have hAP1 : A * P1 = 0 := by
    simp only [P1, mul_sub, mul_one, hA3', sub_self]
  have hAP2 : A * P2 = -P2 := by
    simp only [P2, mul_smul_comm, mul_sub, hA3']; module
  have hP0tr : P0.trace = 1 := by
    simp only [P0, Matrix.trace_smul, Matrix.trace_add, hA2tr, hAtr, smul_eq_mul]; norm_num
  have hP1tr : P1.trace = 1 := by
    simp only [P1, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hA2tr]; norm_num
  have hP2tr : P2.trace = 1 := by
    simp only [P2, Matrix.trace_smul, Matrix.trace_sub, hA2tr, hAtr, smul_eq_mul]; norm_num
  obtain ⟨i0, α0, _, hα0⟩ := exists_unit_col_of_proj P0 hP0H hP00 hP0tr
  obtain ⟨i1, α1, _, hα1⟩ := exists_unit_col_of_proj P1 hP1H hP11 hP1tr
  obtain ⟨i2, α2, _, hα2⟩ := exists_unit_col_of_proj P2 hP2H hP22 hP2tr
  let αv : Fin 3 → ℝ := ![α0, α1, α2]
  let Pv : Fin 3 → Site := ![P0, P1, P2]
  let iv : Fin 3 → Fin 3 := ![i0, i1, i2]
  let U : Site := Matrix.of fun r k => (αv k : ℂ) * Pv k r (iv k)
  have hUU : U.conjTranspose * U = 1 := by
    ext k l
    have hkl : (U.conjTranspose * U) k l =
        (αv k : ℂ) * (αv l : ℂ) * ((Pv k).conjTranspose * Pv l) (iv k) (iv l) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
        star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hkl]
    fin_cases k <;> fin_cases l <;>
      simp [αv, Pv, iv, hP0H.eq, hP1H.eq, hP2H.eq, hP00, hP11, hP22, hP01, hP10, hP02, hP20,
        hP12, hP21, hα0, hα1, hα2]
  have hUU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hUU
  have hAU : A * U = U * Zdiag := by
    ext r k
    have hL : (A * U) r k = (αv k : ℂ) * (A * Pv k) r (iv k) := by
      simp only [Matrix.mul_apply, U, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hR : (U * Zdiag) r k = (αv k : ℂ) * Pv k r (iv k) * zval k := by
      simp only [Zdiag, Matrix.mul_diagonal, U, Matrix.of_apply, zval]
    rw [hL, hR]
    fin_cases k <;> simp [αv, Pv, iv, zval, hAP0, hAP1, hAP2]
  refine ⟨U, hUU, hUU', ?_⟩
  rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-! ### Unitary conjugation on operators -/

def conjU (U : Site) {N : ℕ} (X : Op (Fin 3) (Fin N)) : Op (Fin 3) (Fin N) :=
  Op.tensor (fun _ => U.conjTranspose) * X * Op.tensor (fun _ => U)

theorem conjU_add (U : Site) {N : ℕ} (A B : Op (Fin 3) (Fin N)) :
    conjU U (A + B) = conjU U A + conjU U B := by
  simp only [conjU, mul_add, add_mul]

theorem conjU_sub (U : Site) {N : ℕ} (A B : Op (Fin 3) (Fin N)) :
    conjU U (A - B) = conjU U A - conjU U B := by
  simp only [conjU, mul_sub, sub_mul]

theorem conjU_smul (U : Site) {N : ℕ} (r : ℂ) (A : Op (Fin 3) (Fin N)) :
    conjU U (r • A) = r • conjU U A := by
  simp only [conjU, Matrix.mul_smul, Matrix.smul_mul]

theorem conjU_sum (U : Site) {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Op (Fin 3) (Fin N)) :
    conjU U (∑ i ∈ s, f i) = ∑ i ∈ s, conjU U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjU]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conjU_add, ih]

private theorem embed_sum {k N : ℕ} (e : Fin k ↪ Fin N) {ι : Type*}
    (s : Finset ι) (g : ι → Op (Fin 3) (Fin k)) :
    Op.embed e (∑ i ∈ s, g i) = ∑ i ∈ s, Op.embed e (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Op.embed_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Op.embed_add, ih]

theorem tensor_const_mul_one {N : ℕ} {A B : Site} (h : A * B = 1) :
    Op.tensor (fun _ : Fin N => A) * Op.tensor (fun _ : Fin N => B) = 1 := by
  rw [Op.tensor_mul]
  ext s t
  simp only [Op.tensor_apply, h, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · simp only [hst, ↓reduceIte]
    have hex : ∃ i : Fin N, s i ≠ t i := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem conjU_mul {U : Site} (hU' : U * U.conjTranspose = 1) {N : ℕ}
    (A B : Op (Fin 3) (Fin N)) : conjU U (A * B) = conjU U A * conjU U B := by
  have h1 : Op.tensor (fun _ : Fin N => U) * Op.tensor (fun _ : Fin N => U.conjTranspose) = 1 :=
    tensor_const_mul_one hU'
  simp only [conjU]
  calc
    Op.tensor (fun _ => U.conjTranspose) * (A * B) * Op.tensor (fun _ => U)
        = Op.tensor (fun _ => U.conjTranspose) * A * 1 * B * Op.tensor (fun _ => U) := by
          simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = Op.tensor (fun _ => U.conjTranspose) * A *
          (Op.tensor (fun _ => U) * Op.tensor (fun _ => U.conjTranspose)) * B *
          Op.tensor (fun _ => U) := by rw [h1]
    _ = Op.tensor (fun _ => U.conjTranspose) * A * Op.tensor (fun _ => U) *
          (Op.tensor (fun _ => U.conjTranspose) * B * Op.tensor (fun _ => U)) := by
          simp only [Matrix.mul_assoc]

theorem conjU_lie {U : Site} (hU' : U * U.conjTranspose = 1) {N : ℕ}
    (A B : Op (Fin 3) (Fin N)) : conjU U ⁅A, B⁆ = ⁅conjU U A, conjU U B⁆ := by
  simp only [Ring.lie_def, conjU_sub, conjU_mul hU']

theorem conjU_tensor (U : Site) {N : ℕ} (f : Fin N → Site) :
    conjU U (Op.tensor f) = Op.tensor (fun i => U.conjTranspose * f i * U) := by
  simp only [conjU, Op.tensor_mul]

theorem conjU_t2 (U : Site) (A B : Site) :
    conjU U (t2 A B) = t2 (U.conjTranspose * A * U) (U.conjTranspose * B * U) := by
  rw [t2, t2, conjU_tensor]; congr 1; funext i; fin_cases i <;> rfl

theorem conjU_site {U : Site} (hU : U.conjTranspose * U = 1) {N : ℕ} (M : Site) (j : Fin N) :
    conjU U (Op.site M j) = Op.site (U.conjTranspose * M * U) j := by
  rw [Op.site, Op.site, conjU_tensor]
  congr 1; funext i
  by_cases h : i = j <;> simp [Function.update, h, hU]

theorem conjU_embed {U : Site} (hU : U.conjTranspose * U = 1)
    {k N : ℕ} (e : Fin k ↪ Fin N) (X : Op (Fin 3) (Fin k)) :
    conjU U (Op.embed e X) = Op.embed e (conjU U X) := by
  have hdecomp : X = ∑ p : Fin k → Fin 3, ∑ q : Fin k → Fin 3,
      X p q • Op.tensor (fun i => Eij (p i) (q i)) := by
    ext s t
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Op.tensor_apply, Eij,
      Matrix.single_apply]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro q _ hq
        have hex : ∃ i, q i ≠ t i := by by_contra h; push Not at h; exact hq (funext h)
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
      · simp
    · intro p _ hp
      exact Finset.sum_eq_zero fun q _ => by
        have hex : ∃ i, p i ≠ s i := by by_contra h; push Not at h; exact hp (funext h)
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · simp
  have hembed_tensor : ∀ f : Fin k → Site,
      Op.embed e (Op.tensor f) = Op.tensor (fun j : Fin N =>
        if h : ∃ a, e a = j then f h.choose else 1) := by
    intro f
    ext s t
    simp only [Op.embed_apply, Op.tensor_apply]
    split_ifs with hagree
    · rw [← Finset.prod_subset (Finset.subset_univ (Finset.image e Finset.univ))]
      · rw [Finset.prod_image (fun a _ b _ h => e.injective h)]
        refine Finset.prod_congr rfl fun a _ => ?_
        have hex : ∃ x, e x = e a := ⟨a, rfl⟩
        have hch : hex.choose = a := e.injective hex.choose_spec
        rw [dite_eq_left hex, hch]; rfl
      · intro j _ hj
        have hne : ¬ ∃ a, e a = j := by
          rintro ⟨a, rfl⟩; exact hj (Finset.mem_image_of_mem e (Finset.mem_univ a))
        have hst : s j = t j := hagree j fun a ha => hne ⟨a, ha⟩
        rw [dite_eq_right hne, hst, Matrix.one_apply_eq]
    · push Not at hagree
      obtain ⟨j, hjoff, hne⟩ := hagree
      have hnex : ¬ ∃ a, e a = j := by rintro ⟨a, ha⟩; exact hjoff a ha
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [dite_eq_right hnex, Matrix.one_apply_ne hne])).symm
  rw [hdecomp]
  simp only [embed_sum, conjU_sum, Op.embed_smul, conjU_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [hembed_tensor, conjU_tensor, conjU_tensor, hembed_tensor]
  congr 1; funext j
  split_ifs with h
  · rfl
  · rw [Matrix.mul_one, hU]

theorem conjU_localIdentity {U : Site} (hU : U.conjTranspose * U = 1)
    (hU' : U * U.conjTranspose = 1) {h dh K : Bond} (hl : LocalIdentity h dh K) :
    LocalIdentity (conjU U h) (conjU U dh) (conjU U K) := by
  have h0 := congrArg (conjU U) hl
  simp only [conjU_add, conjU_sub, conjU_smul, conjU_lie hU', leftBond, rightBond,
    conjU_embed hU] at h0
  exact h0

private theorem real_smul_eq_complex_smul_mat {α : Type*} (r : ℝ) (M : Matrix α α ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

def conjUCLM (U : Site) : Bond →L[ℝ] Bond :=
  LinearMap.toContinuousLinearMap
    { toFun := conjU U
      map_add' := conjU_add U
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, real_smul_eq_complex_smul_mat, conjU_smul] }

/-! ### Off-diagonal connectivity of `V` from no common projector -/

theorem offdiag_connected_of_no_common_proj {V : Site} (hVH : V.IsHermitian)
    (hno : ¬∃ P : Site, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      Commute P Zdiag ∧ Commute P V) :
    (V 0 1 ≠ 0 ∨ V 0 2 ≠ 0) ∧ (V 0 1 ≠ 0 ∨ V 1 2 ≠ 0) ∧ (V 0 2 ≠ 0 ∨ V 1 2 ≠ 0) := by
  have h10 : V 1 0 = star (V 0 1) := by
    have h := congrArg (fun M : Site => M 1 0) hVH.eq.symm
    simpa [Matrix.conjTranspose_apply] using h
  have h20 : V 2 0 = star (V 0 2) := by
    have h := congrArg (fun M : Site => M 2 0) hVH.eq.symm
    simpa [Matrix.conjTranspose_apply] using h
  have h21 : V 2 1 = star (V 1 2) := by
    have h := congrArg (fun M : Site => M 2 1) hVH.eq.symm
    simpa [Matrix.conjTranspose_apply] using h
  have mkProj (k : Fin 3) :
      let P : Site := Matrix.diagonal (fun i => if i = k then 1 else 0)
      P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Commute P Zdiag := by
    intro P
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [P]
    · ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [P]
    · intro h; have := congrArg (fun M : Site => M k k) h; simp [P] at this
    · intro h
      have hex : ∃ j : Fin 3, j ≠ k := by
        fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      obtain ⟨j, hj⟩ := hex
      have := congrArg (fun M : Site => M j j) h
      simp [P, hj] at this
    · rw [Commute, SemiconjBy, Zdiag]
      ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [P]
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; push Not at h; rcases h with ⟨h01, h02⟩
    obtain ⟨hH, hsq, hne0, hne1, hZ⟩ := mkProj 0
    refine hno ⟨_, hH, hsq, hne0, hne1, hZ, ?_⟩
    rw [Commute, SemiconjBy]; ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20]
  · by_contra h; push Not at h; rcases h with ⟨h01, h12⟩
    obtain ⟨hH, hsq, hne0, hne1, hZ⟩ := mkProj 1
    refine hno ⟨_, hH, hsq, hne0, hne1, hZ, ?_⟩
    rw [Commute, SemiconjBy]; ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h12, h10, h21]
  · by_contra h; push Not at h; rcases h with ⟨h02, h12⟩
    obtain ⟨hH, hsq, hne0, hne1, hZ⟩ := mkProj 2
    refine hno ⟨_, hH, hsq, hne0, hne1, hZ, ?_⟩
    rw [Commute, SemiconjBy]; ext i j
    fin_cases i <;> fin_cases j <;> simp [h02, h12, h20, h21]

/-! ### `N = 3` periodic bond-density decomposition -/

def pt2 (M : Bond) : Site := Matrix.of fun x y => ∑ z : Fin 3, M ![x, z] ![y, z]
def pt1 (M : Bond) : Site := Matrix.of fun x y => ∑ z : Fin 3, M ![z, x] ![z, y]

def strict2 (M : Bond) : Bond :=
  M - (1 / 3 : ℂ) • Op.site (pt2 M) 0 - (1 / 3 : ℂ) • Op.site (pt1 M) 1 +
    ((1 / 9 : ℂ) * M.trace) • 1

private def bondTrace (X : Triple) : Bond :=
  Matrix.of fun s t => (1 / 3 : ℂ) * ∑ z : Fin 3, X ![s 0, s 1, z] ![t 0, t 1, z]

private def siteTrace (X : Triple) : Site :=
  Matrix.of fun x y => (1 / 9 : ℂ) * ∑ z : Fin 3, ∑ w : Fin 3, X ![x, z, w] ![y, z, w]

theorem trace_t2 (A B : Site) : (t2 A B).trace = A.trace * B.trace := by
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun s => (s 1, s 0)
      invFun := fun p => ![p.2, p.1]
      left_inv := fun s => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  calc
    (t2 A B).trace = ∑ s : Fin 2 → Fin 3, A (s 0) (s 0) * B (s 1) (s 1) := by
      simp [t2, Matrix.trace, Matrix.diag_apply, Op.tensor_apply, Fin.prod_univ_two]
    _ = ∑ p : Fin 3 × Fin 3, A p.2 p.2 * B p.1 p.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = A.trace * B.trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]

theorem pt2_add (A B : Bond) : pt2 (A + B) = pt2 A + pt2 B := by
  ext x y; simp [pt2, Finset.sum_add_distrib]

theorem pt1_add (A B : Bond) : pt1 (A + B) = pt1 A + pt1 B := by
  ext x y; simp [pt1, Finset.sum_add_distrib]

theorem pt2_sub (A B : Bond) : pt2 (A - B) = pt2 A - pt2 B := by
  ext x y; simp [pt2, Finset.sum_sub_distrib]

theorem pt1_sub (A B : Bond) : pt1 (A - B) = pt1 A - pt1 B := by
  ext x y; simp [pt1, Finset.sum_sub_distrib]

theorem pt2_smul (r : ℂ) (A : Bond) : pt2 (r • A) = r • pt2 A := by
  ext x y; simp [pt2, ← Finset.mul_sum]

theorem pt1_smul (r : ℂ) (A : Bond) : pt1 (r • A) = r • pt1 A := by
  ext x y; simp [pt1, ← Finset.mul_sum]

theorem pt2_t2 (A B : Site) : pt2 (t2 A B) = B.trace • A := by
  ext x y
  simp only [pt2, t2, Matrix.of_apply, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm]; rfl

theorem pt1_t2 (A B : Site) : pt1 (t2 A B) = A.trace • B := by
  ext x y
  simp only [pt1, t2, Matrix.of_apply, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem pt2_one : pt2 (1 : Bond) = (3 : ℂ) • (1 : Site) := by
  rw [← t2_one, pt2_t2, Matrix.trace_one, Fintype.card_fin]; rfl

theorem pt1_one : pt1 (1 : Bond) = (3 : ℂ) • (1 : Site) := by
  rw [← t2_one, pt1_t2, Matrix.trace_one, Fintype.card_fin]; rfl

theorem trace_pt2 (M : Bond) : (pt2 M).trace = M.trace := by
  let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun s => (s 0, s 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun s => funext fun i => by fin_cases i <;> rfl }
  rw [Matrix.trace, Matrix.trace]
  change ∑ x : Fin 3, ∑ z : Fin 3, M ![x, z] ![x, z] = ∑ s : Fin 2 → Fin 3, M s s
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem trace_pt1 (M : Bond) : (pt1 M).trace = M.trace := by
  let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p => ![p.2, p.1]
      invFun := fun s => (s 1, s 0)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun s => funext fun i => by fin_cases i <;> rfl }
  rw [Matrix.trace, Matrix.trace]
  change ∑ x : Fin 3, ∑ z : Fin 3, M ![z, x] ![z, x] = ∑ s : Fin 2 → Fin 3, M s s
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem pt2_strict2 (M : Bond) : pt2 (strict2 M) = 0 := by
  simp only [strict2, site0_eq_t2, site1_eq_t2, pt2_add, pt2_sub, pt2_smul, pt2_t2, pt2_one,
    Matrix.trace_one, Fintype.card_fin, trace_pt1, smul_smul]
  module

theorem pt1_strict2 (M : Bond) : pt1 (strict2 M) = 0 := by
  simp only [strict2, site0_eq_t2, site1_eq_t2, pt1_add, pt1_sub, pt1_smul, pt1_t2, pt1_one,
    Matrix.trace_one, Fintype.card_fin, trace_pt2, smul_smul]
  module

theorem bond_decompose (M : Bond) :
    ∃ M1 M2 : Site, ∃ γ : ℂ, M1.trace = 0 ∧ M2.trace = 0 ∧
      M = strict2 M + t2 M1 1 + t2 1 M2 + γ • 1 := by
  let γ : ℂ := (1 / 9 : ℂ) * M.trace
  let M1 : Site := (1 / 3 : ℂ) • pt2 M - γ • 1
  let M2 : Site := (1 / 3 : ℂ) • pt1 M - γ • 1
  refine ⟨M1, M2, γ, ?_, ?_, ?_⟩
  · simp only [M1, γ, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_pt2, Matrix.trace_one,
      Fintype.card_fin]; ring
  · simp only [M2, γ, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_pt1, Matrix.trace_one,
      Fintype.card_fin]; ring
  · simp only [strict2, M1, M2, γ, site0_eq_t2, site1_eq_t2, t2_sub_left, t2_sub_right,
      t2_smul_left, t2_smul_right, t2_one]
    module

private theorem bondTrace_embed0 (M : Bond) (s t : Fin 2 → Fin 3) :
    (∑ z : Fin 3, Op.embed (Chain.shift 0 (by decide : 2 ≤ 3)) M
        ![s 0, s 1, z] ![t 0, t 1, z]) = 3 * M ![s 0, s 1] ![t 0, t 1] := by
  have hterm : ∀ z : Fin 3, Op.embed (Chain.shift 0 (by decide : 2 ≤ 3)) M
      ![s 0, s 1, z] ![t 0, t 1, z] = M ![s 0, s 1] ![t 0, t 1] := fun z => by
    have hcond : ∀ i : Fin 3, (∀ a : Fin 2, Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) a ≠ i) →
        (![s 0, s 1, z] : Fin 3 → Fin 3) i = ![t 0, t 1, z] i := by
      intro i hi; fin_cases i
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
        intro i hi; fin_cases i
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
      intro hc; exact h0 (hc 0 fun a => by fin_cases a <;> decide)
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
        intro i hi; fin_cases i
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
      intro hc; exact h1 (hc 1 fun a => by fin_cases a <;> decide)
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
  simp only [strict2, site0_eq_t2, site1_eq_t2, pt2_add, pt1_add, Matrix.trace_add,
    t2_add_left, t2_add_right, smul_add, mul_add, add_smul]
  module

private theorem strict2_smul (c : ℂ) (A : Bond) : strict2 (c • A) = c • strict2 A := by
  simp only [strict2, site0_eq_t2, site1_eq_t2, pt2_smul, pt1_smul, Matrix.trace_smul, smul_eq_mul,
    t2_smul_left, t2_smul_right, smul_add, smul_sub, smul_smul]
  module

private theorem t2_zero_left (B : Site) : t2 0 B = 0 := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two]

private theorem t2_zero_right (A : Site) : t2 A 0 = 0 := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two]

private theorem strict2_site (M : Site) (j : Fin 2) : strict2 (Op.site M j) = 0 := by
  match j with
  | 0 =>
    simp only [strict2, site0_eq_t2, site1_eq_t2, pt2_t2, pt1_t2, trace_t2, Matrix.trace_one,
      Fintype.card_fin, t2_smul_left, t2_smul_right, t2_one, smul_smul]
    module
  | 1 =>
    simp only [strict2, site0_eq_t2, site1_eq_t2, pt2_t2, pt1_t2, trace_t2, Matrix.trace_one,
      Fintype.card_fin, t2_smul_left, t2_smul_right, t2_one, smul_smul]
    module

private theorem strict2_t2_traceless (A B : Site) (hA : A.trace = 0) (hB : B.trace = 0) :
    strict2 (t2 A B) = t2 A B := by
  simp only [strict2, site0_eq_t2, site1_eq_t2, pt2_t2, pt1_t2, trace_t2, hA, hB, zero_smul,
    mul_zero, t2_zero_left, t2_zero_right, smul_zero, sub_zero, add_zero]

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

theorem decompose_diag_density {c : ℂ} {V : Site} (hVtr : V.trace = 0)
    {g0 : Bond}
    (heq3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) g0 =
      Chain.translationSum .periodic (by decide : 2 ≤ 3) (c • t2 Zdiag Zdiag + Op.site V 0)) :
    ∃ G : Site, ∃ s : ℂ, g0 = hFull c Zdiag V G + s • 1 := by
  let h0 : Bond := c • t2 Zdiag Zdiag + Op.site V 0
  have hstrict : strict2 g0 = c • t2 Zdiag Zdiag := by
    have hb := congrArg (fun X => strict2 (bondTrace X)) heq3
    simp only [bondTrace_sum3, strict2_add, strict2_smul, strict2_site, smul_zero, add_zero] at hb
    rw [hb, strict2_t2_traceless _ _ Zdiag_trace Zdiag_trace]
  obtain ⟨U, W, s, hUtr, hWtr, hg0⟩ := bond_decompose g0
  have hsum : U + W = V := by
    have hst := congrArg siteTrace heq3
    rw [siteTrace_sum3, siteTrace_sum3] at hst
    have h0_pt2 : pt2 h0 = (3 : ℂ) • V := by
      simp only [h0, site0_eq_t2, pt2_add, pt2_smul, pt2_t2, Zdiag_trace, Matrix.trace_one,
        Fintype.card_fin, Nat.cast_ofNat, zero_smul, smul_zero, zero_add]
    have h0_pt1 : pt1 h0 = 0 := by
      simp only [h0, site0_eq_t2, pt1_add, pt1_smul, pt1_t2, Zdiag_trace, hVtr, zero_smul,
        smul_zero, add_zero]
    have h0_tr : h0.trace = 0 := by
      rw [← trace_pt1, h0_pt1, Matrix.trace_zero]
    rw [h0_pt2, h0_pt1, h0_tr] at hst
    have hst' : (1 / 3 : ℂ) • pt2 g0 + (1 / 3 : ℂ) • pt1 g0 + ((1 / 9 : ℂ) * g0.trace) • 1 = V := by
      simpa only [smul_smul, smul_zero, mul_zero, zero_smul, add_zero, one_smul,
        show (1 / 3 : ℂ) * 3 = 1 by norm_num] using hst
    have htr_g0 : g0.trace = 0 := by
      have h := congrArg Matrix.trace hst'
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_pt2, trace_pt1,
        Matrix.trace_one, Fintype.card_fin, hVtr] at h
      linear_combination h
    have hpt2_g0 : pt2 g0 = (3 : ℂ) • U + (3 * s) • 1 := by
      rw [hg0, hstrict]
      simp only [pt2_add, pt2_smul, pt2_t2, pt2_one, Zdiag_trace, hWtr, Matrix.trace_one,
        Fintype.card_fin, zero_smul, smul_zero, zero_add, add_zero, smul_smul]
      module
    have hpt1_g0 : pt1 g0 = (3 : ℂ) • W + (3 * s) • 1 := by
      rw [hg0, hstrict]
      simp only [pt1_add, pt1_smul, pt1_t2, pt1_one, Zdiag_trace, hUtr, Matrix.trace_one,
        Fintype.card_fin, zero_smul, smul_zero, zero_add, add_zero, smul_smul]
      module
    have hs0 : s = 0 := by
      have h := congrArg Matrix.trace hpt2_g0
      simp only [trace_pt2, htr_g0, Matrix.trace_add, Matrix.trace_smul, hUtr, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul] at h
      linear_combination -h / 9
    rw [hpt2_g0, hpt1_g0, hs0, htr_g0] at hst'
    simp only [mul_zero, zero_smul, add_zero, smul_smul,
      show (1 / 3 : ℂ) * 3 = 1 by norm_num, one_smul] at hst'
    exact hst'
  let G : Site := (1 / 2 : ℂ) • (U - W)
  refine ⟨G, s, ?_⟩
  rw [hg0, hstrict]
  have hUeq : U = (1 / 2 : ℂ) • V + G := by
    rw [← hsum]; dsimp only [G]; module
  have hWeq : W = (1 / 2 : ℂ) • V - G := by
    rw [← hsum]; dsimp only [G]; module
  rw [hUeq, hWeq]
  simp only [hFull, hSym, hZ, hV, hGauge, t2_add_left, t2_sub_right, t2_smul_left, t2_smul_right,
    smul_add]
  abel

/-! ### Closedness of `Vtel` and differentiation at `t = 0` -/

private def entryCLM (i j : Fin 3 → Fin 3) : Triple →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun r M => by simp [Complex.real_smul] }

private def leftBondCLM : Bond →L[ℝ] Triple :=
  LinearMap.toContinuousLinearMap
    { toFun := leftBond
      map_add' := leftBond_add
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, real_smul_eq_complex_smul_mat, leftBond_smul] }

private def rightBondCLM : Bond →L[ℝ] Triple :=
  LinearMap.toContinuousLinearMap
    { toFun := rightBond
      map_add' := rightBond_add
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, real_smul_eq_complex_smul_mat, rightBond_smul] }

theorem entryDeriv_of_hasDerivAt {f : ℝ → Triple} {f' : Triple}
    (hf : HasDerivAt f f' 0) (i j : Fin 3 → Fin 3) :
    HasDerivAt (fun t => f t i j) (f' i j) 0 :=
  (entryCLM i j).hasFDerivAt.comp_hasDerivAt 0 hf

theorem entryDeriv_add {f g : ℝ → Triple} {f' g' : Triple}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (f t + g t) i j) ((f' + g') i j) 0 :=
  fun i j => (hf i j).add (hg i j)

theorem entryDeriv_sub {f g : ℝ → Triple} {f' g' : Triple}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (f t - g t) i j) ((f' - g') i j) 0 :=
  fun i j => (hf i j).sub (hg i j)

theorem entryDeriv_smul (z : ℂ) {f : ℝ → Triple} {f' : Triple}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (z • f t) i j) ((z • f') i j) 0 := fun i j => by
  have h : HasDerivAt (fun t => z * f t i j) (0 * f 0 i j + z * f' i j) 0 :=
    (hasDerivAt_const 0 z).mul (hf i j)
  simpa only [zero_mul, zero_add, Matrix.smul_apply, smul_eq_mul] using h

theorem entryDeriv_mul {f g : ℝ → Triple} {f' g' : Triple}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (f t * g t) i j) ((f' * g 0 + f 0 * g') i j) 0 := fun i j => by
  have hsum : HasDerivAt (fun t => ∑ k, f t i k * g t k j)
      (∑ k, (f' i k * g 0 k j + f 0 i k * g' k j)) 0 :=
    HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

theorem entryDeriv_lie {f g : ℝ → Triple} {f' g' : Triple}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) 0) :
    ∀ i j, HasDerivAt (fun t => ⁅f t, g t⁆ i j) ((⁅f', g 0⁆ + ⁅f 0, g'⁆) i j) 0 := fun i j => by
  have hfg := entryDeriv_mul hf hg i j
  have hgf := entryDeriv_mul hg hf i j
  have hsub := hfg.sub hgf
  have hfn : (fun t => ⁅f t, g t⁆ i j) = (fun t => (f t * g t) i j - (g t * f t) i j) := by
    funext t; rfl
  have hder : (⁅f', g 0⁆ + ⁅f 0, g'⁆) i j =
      (f' * g 0 + f 0 * g') i j - (g' * f 0 + g 0 * f') i j := by
    simp only [Ring.lie_def, Matrix.add_apply, Matrix.sub_apply]; ring
  rw [hfn, hder]
  exact hsub

theorem mem_Vtel_of_entryDeriv {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → Triple} {d : Triple}
    (hmem : ∀ t ∈ Set.Ioo (-ε) ε, φ t ∈ Vtel)
    (hd : ∀ i j, HasDerivAt (fun t => φ t i j) (d i j) 0) :
    d ∈ Vtel := by
  have hcl : IsClosed (Vtel : Set Triple) := Submodule.isClosed_of_finiteDimensional Vtel
  let u : ℕ → ℝ := fun n => (ε / 2) / (n + 1 : ℝ)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n => div_pos (half_pos hε) (by positivity)
  have hu_lt : ∀ n : ℕ, u n < ε := fun n => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : u n ≤ ε / 2 := div_le_self (le_of_lt (half_pos hε)) h1
    linarith
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u ?_
      (Filter.Eventually.of_forall fun n => ne_of_gt (hu_pos n))
    simpa [u] using tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have htend : Filter.Tendsto (fun n => ((u n)⁻¹ : ℂ) • (φ (u n) - φ 0)) Filter.atTop (nhds d) := by
    change Filter.Tendsto (fun n (i j : Fin 3 → Fin 3) => (((u n)⁻¹ : ℂ) • (φ (u n) - φ 0)) i j)
      Filter.atTop (nhds (fun i j => d i j))
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro j
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hd i j)).comp hu_tendsto
    simpa [Function.comp_def, Complex.real_smul, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul] using h1
  refine hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  exact Vtel.smul_mem _ (Vtel.sub_mem
    (hmem (u n) ⟨by linarith [hu_pos n], hu_lt n⟩)
    (hmem 0 ⟨neg_lt_zero.mpr hε, hε⟩))

theorem deriv_localIdentity_mem_Vtel {ε : ℝ} (hε : 0 < ε) {g : ℝ → Bond}
    (hgsmooth : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε))
    (hgloc : ∀ t ∈ Set.Ioo (-ε) ε, ∃ K, LocalIdentity (g t) (deriv g t) K) :
    (dcOp (g 0) + Lin (g 0) (deriv g 0) ∈ Vtel) ∧
    (Dop (g 0) (deriv g 0) + Lin (g 0) (deriv (deriv g) 0) ∈ Vtel) := by
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hmem : ∀ t ∈ Set.Ioo (-ε) ε, dcOp (g t) + Lin (g t) (deriv g t) ∈ Vtel := fun t ht => by
    obtain ⟨K, hK⟩ := hgloc t ht
    exact ⟨K, hK.symm⟩
  refine ⟨hmem 0 h0mem, ?_⟩
  have hg1 : HasDerivAt g (deriv g 0) 0 :=
    ((hgsmooth.differentiableOn (by simp) 0 h0mem).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo h0mem)).hasDerivAt
  have hdg_smooth : ContDiffOn ℝ 1 (deriv g) (Set.Ioo (-ε) ε) :=
    ContDiffOn.deriv_of_isOpen hgsmooth isOpen_Ioo (by simp)
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    ((hdg_smooth.differentiableOn (by simp) 0 h0mem).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo h0mem)).hasDerivAt
  have hL1 : ∀ i j, HasDerivAt (fun t => leftBond (g t) i j) (leftBond (deriv g 0) i j) 0 :=
    entryDeriv_of_hasDerivAt (leftBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg1)
  have hR1 : ∀ i j, HasDerivAt (fun t => rightBond (g t) i j) (rightBond (deriv g 0) i j) 0 :=
    entryDeriv_of_hasDerivAt (rightBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg1)
  have hL2 : ∀ i j, HasDerivAt (fun t => leftBond (deriv g t) i j)
      (leftBond (deriv (deriv g) 0) i j) 0 :=
    entryDeriv_of_hasDerivAt (leftBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg2)
  have hR2 : ∀ i j, HasDerivAt (fun t => rightBond (deriv g t) i j)
      (rightBond (deriv (deriv g) 0) i j) 0 :=
    entryDeriv_of_hasDerivAt (rightBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg2)
  have hdc := entryDeriv_lie (entryDeriv_add hL1 hR1) (entryDeriv_lie hL1 hR1)
  have hlin_raw := entryDeriv_add (entryDeriv_add (entryDeriv_lie hL1 hL2) (entryDeriv_lie hL1 hR2))
    (entryDeriv_lie hR1 hL2)
  have hlin_simp :
      ((⁅leftBond (deriv g 0), leftBond (deriv g 0)⁆ + ⁅leftBond (g 0), leftBond (deriv (deriv g) 0)⁆) +
       (⁅leftBond (deriv g 0), rightBond (deriv g 0)⁆ + ⁅leftBond (g 0), rightBond (deriv (deriv g) 0)⁆) +
       (⁅rightBond (deriv g 0), leftBond (deriv g 0)⁆ + ⁅rightBond (g 0), leftBond (deriv (deriv g) 0)⁆)) =
      Li (g 0) (deriv (deriv g) 0) := by
    have hskew : ⁅rightBond (deriv g 0), leftBond (deriv g 0)⁆ =
        -⁅leftBond (deriv g 0), rightBond (deriv g 0)⁆ := by simp only [Ring.lie_def, neg_sub]
    rw [lie_self_zero, hskew, Li]; abel
  have hlin : ∀ i j, HasDerivAt (fun t => Li (g t) (deriv g t) i j)
      (Li (g 0) (deriv (deriv g) 0) i j) 0 := fun i j => by
    simpa only [Li, hlin_simp] using hlin_raw i j
  have hIlin := entryDeriv_smul Complex.I hlin
  exact mem_Vtel_of_entryDeriv hε hmem (entryDeriv_add hdc hIlin)

/-- Lemma 3: Differentiating `dcOp - Li E0r ∈ Vtel` along `G + t • B` eliminates `hGauge B`. -/
theorem Dop_gauge_sub_Li_dE0r_mem_Vtel (c : ℂ) (Z V G B : Site) :
    Dop (hFull c Z V G) (hGauge B) - Li (hFull c Z V G) (c • E1Z Z B + E1V V B) ∈ Vtel := by
  let γ : ℝ → Bond := fun t => hFull c Z V (G + (t : ℂ) • B)
  let η : ℝ → Bond := fun t => E0r c Z V (G + (t : ℂ) • B)
  have hγ_eq : ∀ t : ℝ, γ t = hFull c Z V G + (t : ℂ) • hGauge B := fun t => by
    simp only [γ, hFull, hGauge, t2_add_left, t2_add_right, t2_smul_left, t2_smul_right, smul_sub]
    abel
  have hη_eq : ∀ t : ℝ, η t = E0r c Z V G + (t : ℂ) • (c • E1Z Z B + E1V V B) := fun t => by
    simp only [η, E0r, E1Z, E1V, lie_add_right, lie_smul_right, t2_add_left, t2_add_right,
      t2_smul_left, t2_smul_right, smul_add, smul_smul]
    module
  have haff : ∀ (X Y : Triple), ∀ i j,
      HasDerivAt (fun t : ℝ => (X + (t : ℂ) • Y) i j) (Y i j) 0 := fun X Y i j => by
    have h1 : HasDerivAt (fun t : ℝ => X i j + (t : ℂ) * Y i j) (0 + 1 * Y i j) 0 :=
      (hasDerivAt_const 0 (X i j)).add ((Complex.ofRealCLM.hasDerivAt).mul_const (Y i j))
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add, one_mul] using h1
  have hLγ : ∀ i j, HasDerivAt (fun t : ℝ => leftBond (γ t) i j) (leftBond (hGauge B) i j) 0 :=
    fun i j => by
      have hfn : (fun t : ℝ => leftBond (γ t) i j) =
          fun t : ℝ => (leftBond (hFull c Z V G) + (t : ℂ) • leftBond (hGauge B)) i j := by
        funext t; rw [hγ_eq, leftBond_add, leftBond_smul]
      rw [hfn]; exact haff _ _ i j
  have hRγ : ∀ i j, HasDerivAt (fun t : ℝ => rightBond (γ t) i j) (rightBond (hGauge B) i j) 0 :=
    fun i j => by
      have hfn : (fun t : ℝ => rightBond (γ t) i j) =
          fun t : ℝ => (rightBond (hFull c Z V G) + (t : ℂ) • rightBond (hGauge B)) i j := by
        funext t; rw [hγ_eq, rightBond_add, rightBond_smul]
      rw [hfn]; exact haff _ _ i j
  have hLη : ∀ i j, HasDerivAt (fun t : ℝ => leftBond (η t) i j)
      (leftBond (c • E1Z Z B + E1V V B) i j) 0 :=
    fun i j => by
      have hfn : (fun t : ℝ => leftBond (η t) i j) =
          fun t : ℝ => (leftBond (E0r c Z V G) + (t : ℂ) • leftBond (c • E1Z Z B + E1V V B)) i j := by
        funext t; rw [hη_eq, leftBond_add, leftBond_smul]
      rw [hfn]; exact haff _ _ i j
  have hRη : ∀ i j, HasDerivAt (fun t : ℝ => rightBond (η t) i j)
      (rightBond (c • E1Z Z B + E1V V B) i j) 0 :=
    fun i j => by
      have hfn : (fun t : ℝ => rightBond (η t) i j) =
          fun t : ℝ => (rightBond (E0r c Z V G) + (t : ℂ) • rightBond (c • E1Z Z B + E1V V B)) i j := by
        funext t; rw [hη_eq, rightBond_add, rightBond_smul]
      rw [hfn]; exact haff _ _ i j
  have hdc := entryDeriv_lie (entryDeriv_add hLγ hRγ) (entryDeriv_lie hLγ hRγ)
  have hli := entryDeriv_add (entryDeriv_add (entryDeriv_lie hLγ hLη) (entryDeriv_lie hLγ hRη))
    (entryDeriv_lie hRγ hLη)
  have hγ0 : γ 0 = hFull c Z V G := by rw [hγ_eq]; simp
  have hη0 : η 0 = E0r c Z V G := by rw [hη_eq]; simp
  have hdiff_mem : Dop (hFull c Z V G) (hGauge B) -
      (Li (hGauge B) (E0r c Z V G) + Li (hFull c Z V G) (c • E1Z Z B + E1V V B)) ∈ Vtel := by
    refine mem_Vtel_of_entryDeriv (ε := 1) zero_lt_one
      (fun t _ => dcOp_sub_Li_E0r_mem_Vtel c Z V (G + (t : ℂ) • B)) ?_
    intro i j
    have h0 := entryDeriv_sub hdc hli i j
    have hd_eq :
        (⁅leftBond (hGauge B) + rightBond (hGauge B), ⁅leftBond (γ 0), rightBond (γ 0)⁆⁆ +
          ⁅leftBond (γ 0) + rightBond (γ 0),
            ⁅leftBond (hGauge B), rightBond (γ 0)⁆ + ⁅leftBond (γ 0), rightBond (hGauge B)⁆⁆) -
        ((⁅leftBond (hGauge B), leftBond (η 0)⁆ + ⁅leftBond (γ 0), leftBond (c • E1Z Z B + E1V V B)⁆) +
         (⁅leftBond (hGauge B), rightBond (η 0)⁆ + ⁅leftBond (γ 0), rightBond (c • E1Z Z B + E1V V B)⁆) +
         (⁅rightBond (hGauge B), leftBond (η 0)⁆ + ⁅rightBond (γ 0), leftBond (c • E1Z Z B + E1V V B)⁆)) =
        Dop (hFull c Z V G) (hGauge B) -
          (Li (hGauge B) (E0r c Z V G) + Li (hFull c Z V G) (c • E1Z Z B + E1V V B)) := by
      rw [hγ0, hη0, Dop, BD, Li, Li]; abel
    simpa only [dcOp, Li, hd_eq] using h0
  have hadd := Vtel.add_mem hdiff_mem (Li_gauge_mem_Vtel B (E0r c Z V G))
  convert hadd using 1
  abel

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition
