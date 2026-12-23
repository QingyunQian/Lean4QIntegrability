module

public import Lean4QIntegrability.Criteria.RegularTwoParameterRMatrix.Basic
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Universal zero-singularity eight-vertex B R-matrix for canonical planar free-fermion
spin-half chains with normal field:

`H = (Jp + γ) XX + (Jp - γ) YY + D (XY - YX) + (h / 2) (Z₁ + Z₂)`.

Setting `r² = h² - 4 Jp²` and `m² = 4 γ²`, we avoid all divisions by `Jp`, `γ`, `D`, `h`,
or `r²` by defining on a small polydisk around `(0, 0)`:

- `Cq(x) = exp ((1 / 2) * log (1 - r² x²))`,
- `Dq(x) = exp ((1 / 2) * log (1 + m² x²))`,
- `addX(a, b) = (a Cq(b) Dq(b) + b Cq(a) Dq(a)) / (1 + m² r² a² b²)`,
- `X = addX(u, -v)`.

With `ch = cosh (2 D (u - v))`, `sh = sinh (2 D (u - v))`,
`Ap = h cosh (2 D (u + v)) + 2 Jp sinh (2 D (u + v))`, and
`Am = 2 Jp cosh (2 D (u + v)) + h sinh (2 D (u + v))`,
the rescaled braid gate `F` has entries `ap = ch Cq + i Ap X Dq`, `am = ch Cq - i Ap X Dq`,
`o = Dq`, `cp = i Am X Dq + sh Cq`, `cm = i Am X Dq - sh Cq`, `d = 2 i γ X Cq`, and
`C(u, v) = Dq(X)⁻¹ • F(u, v)` is analytic near `(0, 0)`, satisfies `C(z, z) = 1`, solves
the braid Yang–Baxter equation (via 12 polynomial identities reduced modulo the six
quadratic relations for `C₁, D₁, C₃, D₃, ch₁, ch₃`), and differentiates along the real
diagonal to a Hermitian multiple of the shifted bond density matching `H` at `t = 0`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.FreeFermion8vB

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition
  (leftBond rightBond leftBond_apply rightBond_apply IsBondDensity)
open NotApplicable (strictPart_eq_bondDensity)
open ReshetikhinFamily (fieldBondDensity fieldBondDensity_isBondDensity)
open scoped Matrix.Norms.Operator

noncomputable section

abbrev Bond := Op (Fin 2) (Fin 2)
abbrev Triple := Op (Fin 2) (Fin 3)

/-! ### Canonical planar exchange and bond density -/

def planarJ (Jp γ D : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Jp + γ, D, 0], ![-D, Jp - γ, 0], ![0, 0, 0]]

def planarCanon (Jp γ D h : ℝ) : Parameters :=
  ⟨planarJ Jp γ D, ![0, 0, h]⟩

def planarCanonBond (Jp γ D h : ℝ) : Bond :=
  bondDensity (planarCanon Jp γ D h) +
    ((h / 2 : ℝ) : ℂ) • (Op.site Pauli.Z.matrix 0 + Op.site Pauli.Z.matrix 1)

private theorem planarCanonBond_eq_pauli (Jp γ D h : ℝ) :
    planarCanonBond Jp γ D h =
      ((Jp + γ : ℝ) : ℂ) • PauliString.toOp ![Pauli.X, Pauli.X] +
      ((Jp - γ : ℝ) : ℂ) • PauliString.toOp ![Pauli.Y, Pauli.Y] +
      (D : ℂ) • (PauliString.toOp ![Pauli.X, Pauli.Y] - PauliString.toOp ![Pauli.Y, Pauli.X]) +
      ((h / 2 : ℝ) : ℂ) • (Op.site Pauli.Z.matrix 0 + Op.site Pauli.Z.matrix 1) := by
  simp only [planarCanonBond, bondDensity, planarCanon, planarJ, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, axis, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_neg,
    neg_smul, sub_eq_add_neg, smul_add, smul_neg]
  abel

private theorem planarCanonBond_isHermitian (Jp γ D h : ℝ) :
    (planarCanonBond Jp γ D h).IsHermitian := by
  have hsite (i : Fin 2) : (Op.site Pauli.Z.matrix i).IsHermitian := by
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1; funext k
    by_cases hk : k = i <;> simp [hk, (Pauli.matrix_isHermitian .Z).eq]
  have hbond : (bondDensity (planarCanon Jp γ D h)).IsHermitian :=
    bondDensity_isHermitian (planarCanon Jp γ D h)
  rw [planarCanonBond, Matrix.IsHermitian, Matrix.conjTranspose_add, hbond.eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_add, (hsite 0).eq, (hsite 1).eq]
  simp

private theorem translationSum_site_pair (N : ℕ) (h₂ : 2 ≤ N) :
    Chain.translationSum .periodic h₂ (Op.site Pauli.Z.matrix (0 : Fin 2) + Op.site Pauli.Z.matrix 1) =
      (2 : ℂ) • ∑ j : Fin N, Op.site Pauli.Z.matrix j := by
  have hemb0 (j : Fin N) :
      Op.embed (Chain.shift j h₂) (Op.site Pauli.Z.matrix (0 : Fin 2)) = Op.site Pauli.Z.matrix j := by
    have h := NoHigherLocalCharges.XXX.embed_site (Chain.shift j h₂) Pauli.Z.matrix (0 : Fin 2)
    have h0 : Chain.shift j h₂ (0 : Fin 2) = j := by
      apply Fin.ext
      change (Chain.offset j 0).val = j.val
      simp
    rwa [h0] at h
  have hemb1 (j : Fin N) :
      Op.embed (Chain.shift j h₂) (Op.site Pauli.Z.matrix (1 : Fin 2)) =
        Op.site Pauli.Z.matrix (j + ⟨1 % N, Nat.mod_lt _ (by omega)⟩) := by
    have h := NoHigherLocalCharges.XXX.embed_site (Chain.shift j h₂) Pauli.Z.matrix (1 : Fin 2)
    have h1 : Chain.shift j h₂ (1 : Fin 2) = j + ⟨1 % N, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      change (Chain.offset j 1).val = (j + ⟨1 % N, Nat.mod_lt _ (by omega)⟩).val
      simp [Chain.offset_val, Fin.val_add, Nat.mod_eq_of_lt (show 1 < N by omega)]
    rwa [h1] at h
  change ∑ j : Fin N, Op.embed (Chain.shift j h₂)
      (Op.site Pauli.Z.matrix (0 : Fin 2) + Op.site Pauli.Z.matrix 1) = _
  rw [Finset.sum_congr rfl fun j _ => Op.embed_add (Chain.shift j h₂) _ _,
    Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ => hemb0 j,
    Finset.sum_congr rfl fun j _ => hemb1 j]
  have : NeZero N := ⟨by omega⟩
  have hshift :
      ∑ j : Fin N, Op.site Pauli.Z.matrix (j + ⟨1 % N, Nat.mod_lt _ (by omega)⟩) =
        ∑ j : Fin N, Op.site Pauli.Z.matrix j :=
    Finset.sum_equiv (Equiv.addRight ⟨1 % N, Nat.mod_lt _ (by omega)⟩)
      (by simp) (fun _ _ => rfl)
  rw [hshift, ← two_smul ℂ]

theorem planarCanonBond_isBondDensity (Jp γ D h : ℝ) :
    IsBondDensity (SpinHalfNearestNeighbor.periodic.family (planarCanon Jp γ D h))
      (planarCanonBond Jp γ D h) := by
  refine ⟨planarCanonBond_isHermitian Jp γ D h, fun N hN h₂ => ?_⟩
  change Chain.translationSum .periodic h₂ (planarCanonBond Jp γ D h) =
    hamiltonian .periodic (planarCanon Jp γ D h) N
  rw [planarCanonBond, Chain.translationSum, Finset.sum_congr rfl fun j _ =>
    by rw [Op.embed_add, Op.embed_smul], Finset.sum_add_distrib, ← Finset.smul_sum]
  change Chain.translationSum .periodic h₂ (bondDensity (planarCanon Jp γ D h)) +
      ((h / 2 : ℝ) : ℂ) • Chain.translationSum .periodic h₂
        (Op.site Pauli.Z.matrix (0 : Fin 2) + Op.site Pauli.Z.matrix 1) = _
  rw [translationSum_site_pair N h₂, smul_smul,
    show ((h / 2 : ℝ) : ℂ) * 2 = (h : ℂ) by push_cast; ring]
  simp only [hamiltonian, h₂, ↓reduceDIte, planarCanon,
    Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, axis,
    Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add, Finset.smul_sum]

theorem bondDensity_planarCanon_ne_zero {Jp γ D h : ℝ} (hne : Jp ≠ 0 ∨ γ ≠ 0 ∨ D ≠ 0) :
    bondDensity (planarCanon Jp γ D h) ≠ 0 := by
  intro hz
  have e03 := congrFun (congrFun hz ![0, 0]) ![1, 1]
  have e12 := congrFun (congrFun hz ![0, 1]) ![1, 0]
  have hval03 : bondDensity (planarCanon Jp γ D h) ![0, 0] ![1, 1] = (2 * γ : ℂ) := by
    simp [bondDensity, planarCanon, planarJ, Fin.sum_univ_three, axis, PauliString.toOp,
      Pauli.matrix, Fin.prod_univ_two, Complex.I_mul_I]
    ring
  have hval12 : bondDensity (planarCanon Jp γ D h) ![0, 1] ![1, 0] =
      (2 * Jp : ℂ) + 2 * Complex.I * (D : ℂ) := by
    simp [bondDensity, planarCanon, planarJ, Fin.sum_univ_three, axis, PauliString.toOp,
      Pauli.matrix, Fin.prod_univ_two, Complex.I_mul_I]
    ring
  rw [hval03] at e03
  rw [hval12] at e12
  have hre03 : 2 * γ = 0 := by
    have := congrArg Complex.re e03
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
  have hre12 : 2 * Jp = 0 := by
    have := congrArg Complex.re e12
    simpa [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] using this
  have him12 : 2 * D = 0 := by
    have := congrArg Complex.im e12
    simpa [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] using this
  rcases hne with hJ | hγ | hD
  · exact hJ (by linarith)
  · exact hγ (by linarith)
  · exact hD (by linarith)

theorem strictPart_planarCanonBond_ne_zero {Jp γ D h : ℝ} (hne : Jp ≠ 0 ∨ γ ≠ 0 ∨ D ≠ 0) :
    GeneralizedReshetikhinCondition.strictPart (planarCanonBond Jp γ D h) ≠ 0 := by
  have hb := planarCanonBond_isBondDensity Jp γ D h
  rw [strictPart_eq_bondDensity (planarCanon Jp γ D h) hb]
  exact bondDensity_planarCanon_ne_zero hne

/-! ### Singularity-free elliptic addition coordinate -/

private def Cq (r2 x : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - r2 * x ^ 2))

private def Dq (m2 x : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + m2 * x ^ 2))

private def addX (r2 m2 a b : ℂ) : ℂ :=
  (a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) / (1 + m2 * r2 * a ^ 2 * b ^ 2)

private def subX (r2 m2 a b : ℂ) : ℂ := addX r2 m2 a (-b)

private theorem Cq_zero (r2 : ℂ) : Cq r2 0 = 1 := by simp [Cq]
private theorem Dq_zero (m2 : ℂ) : Dq m2 0 = 1 := by simp [Dq]
private theorem Cq_neg (r2 x : ℂ) : Cq r2 (-x) = Cq r2 x := by simp [Cq]
private theorem Dq_neg (m2 x : ℂ) : Dq m2 (-x) = Dq m2 x := by simp [Dq]

private theorem addX_zero_right (r2 m2 a : ℂ) : addX r2 m2 a 0 = a := by
  simp [addX, Cq_zero, Dq_zero]

private theorem addX_zero_left (r2 m2 b : ℂ) : addX r2 m2 0 b = b := by
  simp [addX, Cq_zero, Dq_zero]

private theorem subX_self (r2 m2 a : ℂ) : subX r2 m2 a a = 0 := by
  simp only [subX, addX, Cq_neg, Dq_neg]
  rw [show a * Cq r2 a * Dq m2 a + -a * Cq r2 a * Dq m2 a = 0 by ring, zero_div]

private theorem addX_comm (r2 m2 a b : ℂ) : addX r2 m2 a b = addX r2 m2 b a := by
  unfold addX; congr 1 <;> ring

private theorem Cq_sq {r2 x : ℂ} (h : 1 - r2 * x ^ 2 ≠ 0) :
    Cq r2 x ^ 2 = 1 - r2 * x ^ 2 := by
  rw [Cq, ← Complex.exp_nat_mul]
  have e : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (1 - r2 * x ^ 2)) =
      Complex.log (1 - r2 * x ^ 2) := by norm_num; ring
  rw [e, Complex.exp_log h]

private theorem Dq_sq {m2 x : ℂ} (h : 1 + m2 * x ^ 2 ≠ 0) :
    Dq m2 x ^ 2 = 1 + m2 * x ^ 2 := by
  rw [Dq, ← Complex.exp_nat_mul]
  have e : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (1 + m2 * x ^ 2)) =
      Complex.log (1 + m2 * x ^ 2) := by norm_num; ring
  rw [e, Complex.exp_log h]

private theorem hasDerivAt_Cq {r2 x : ℂ} (h : 1 - r2 * x ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (Cq r2) (-(r2 * x) / Cq r2 x) x := by
  have hne : 1 - r2 * x ^ 2 ≠ 0 := Complex.slitPlane_ne_zero h
  have hd : HasDerivAt (fun w => 1 - r2 * w ^ 2) (-(2 * r2 * x)) x := by
    convert HasDerivAt.const_sub 1 ((hasDerivAt_pow 2 x).const_mul r2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hexp := ((hd.clog h).const_mul (1 / 2 : ℂ)).cexp
  convert hexp using 1
  · funext w; rfl
  · have hCne : Cq r2 x ≠ 0 := Complex.exp_ne_zero _
    have hsq := Cq_sq hne
    have : Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - r2 * x ^ 2)) = Cq r2 x := rfl
    rw [this, ← hsq]
    field_simp [hCne]

private theorem hasDerivAt_Dq {m2 x : ℂ} (h : 1 + m2 * x ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (Dq m2) (m2 * x / Dq m2 x) x := by
  have hne : 1 + m2 * x ^ 2 ≠ 0 := Complex.slitPlane_ne_zero h
  have hd : HasDerivAt (fun w => 1 + m2 * w ^ 2) (2 * m2 * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul m2).const_add 1 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hexp := ((hd.clog h).const_mul (1 / 2 : ℂ)).cexp
  convert hexp using 1
  · funext w; rfl
  · have hDne : Dq m2 x ≠ 0 := Complex.exp_ne_zero _
    have hsq := Dq_sq hne
    have : Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + m2 * x ^ 2)) = Dq m2 x := rfl
    rw [this, ← hsq]
    field_simp [hDne]

private theorem analyticAt_Cq {r2 x : ℂ} (h : 1 - r2 * x ^ 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (Cq r2) x := by
  have hopen : IsOpen {w : ℂ | 1 - r2 * w ^ 2 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
  have hdiff : DifferentiableOn ℂ (Cq r2) {w : ℂ | 1 - r2 * w ^ 2 ∈ Complex.slitPlane} :=
    fun w hw => (hasDerivAt_Cq hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds h)

private theorem analyticAt_Dq {m2 x : ℂ} (h : 1 + m2 * x ^ 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (Dq m2) x := by
  have hopen : IsOpen {w : ℂ | 1 + m2 * w ^ 2 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
  have hdiff : DifferentiableOn ℂ (Dq m2) {w : ℂ | 1 + m2 * w ^ 2 ∈ Complex.slitPlane} :=
    fun w hw => (hasDerivAt_Dq hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds h)

private theorem eq_of_sq_eq_of_re_pos {x y : ℂ} (hsq : x ^ 2 = y ^ 2)
    (hx : 0 < x.re) (hy : 0 < y.re) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have : x.re = -y.re := congrArg Complex.re h
    linarith

private theorem Cq_addX_eq {r2 m2 a b : ℂ}
    (haC : 1 - r2 * a ^ 2 ≠ 0) (haD : 1 + m2 * a ^ 2 ≠ 0)
    (hbC : 1 - r2 * b ^ 2 ≠ 0) (hbD : 1 + m2 * b ^ 2 ≠ 0)
    (hden : 1 + m2 * r2 * a ^ 2 * b ^ 2 ≠ 0)
    (habC : 1 - r2 * addX r2 m2 a b ^ 2 ≠ 0)
    (hreL : 0 < (Cq r2 (addX r2 m2 a b)).re)
    (hreR : 0 < ((Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) /
      (1 + m2 * r2 * a ^ 2 * b ^ 2)).re) :
    Cq r2 (addX r2 m2 a b) =
      (Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) /
        (1 + m2 * r2 * a ^ 2 * b ^ 2) := by
  apply eq_of_sq_eq_of_re_pos _ hreL hreR
  rw [Cq_sq habC, div_pow, eq_div_iff (pow_ne_zero 2 hden)]
  have h1 := Cq_sq haC
  have h2 := Dq_sq haD
  have h3 := Cq_sq hbC
  have h4 := Dq_sq hbD
  unfold addX
  have hL : (1 - r2 * ((a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) /
      (1 + m2 * r2 * a ^ 2 * b ^ 2)) ^ 2) * (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 =
      (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 -
        r2 * (a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2 := by
    have hden' : (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    calc
      (1 - r2 * ((a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) /
          (1 + m2 * r2 * a ^ 2 * b ^ 2)) ^ 2) * (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2
          = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 -
              r2 * (((a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2 /
                (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2) * (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2) := by
            rw [div_pow]; ring
      _ = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 -
              r2 * (a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2 := by
            rw [div_mul_cancel₀ _ hden']
  rw [hL]
  calc
    (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 -
        r2 * (a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2
        = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 -
            r2 * a ^ 2 * Cq r2 b ^ 2 * Dq m2 b ^ 2 -
            r2 * b ^ 2 * Cq r2 a ^ 2 * Dq m2 a ^ 2 -
            2 * r2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by ring
    _ = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 -
            r2 * a ^ 2 * (1 - r2 * b ^ 2) * (1 + m2 * b ^ 2) -
            r2 * b ^ 2 * (1 - r2 * a ^ 2) * (1 + m2 * a ^ 2) -
            2 * r2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by rw [h1, h2, h3, h4]
    _ = (1 - r2 * a ^ 2) * (1 - r2 * b ^ 2) +
            r2 ^ 2 * a ^ 2 * b ^ 2 * (1 + m2 * a ^ 2) * (1 + m2 * b ^ 2) -
            2 * r2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by ring
    _ = Cq r2 a ^ 2 * Cq r2 b ^ 2 +
            r2 ^ 2 * a ^ 2 * b ^ 2 * Dq m2 a ^ 2 * Dq m2 b ^ 2 -
            2 * r2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by rw [← h1, ← h2, ← h3, ← h4]
    _ = (Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) ^ 2 := by ring

private theorem Dq_addX_eq {r2 m2 a b : ℂ}
    (haC : 1 - r2 * a ^ 2 ≠ 0) (haD : 1 + m2 * a ^ 2 ≠ 0)
    (hbC : 1 - r2 * b ^ 2 ≠ 0) (hbD : 1 + m2 * b ^ 2 ≠ 0)
    (hden : 1 + m2 * r2 * a ^ 2 * b ^ 2 ≠ 0)
    (habD : 1 + m2 * addX r2 m2 a b ^ 2 ≠ 0)
    (hreL : 0 < (Dq m2 (addX r2 m2 a b)).re)
    (hreR : 0 < ((Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) /
      (1 + m2 * r2 * a ^ 2 * b ^ 2)).re) :
    Dq m2 (addX r2 m2 a b) =
      (Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) /
        (1 + m2 * r2 * a ^ 2 * b ^ 2) := by
  apply eq_of_sq_eq_of_re_pos _ hreL hreR
  rw [Dq_sq habD, div_pow, eq_div_iff (pow_ne_zero 2 hden)]
  have h1 := Cq_sq haC
  have h2 := Dq_sq haD
  have h3 := Cq_sq hbC
  have h4 := Dq_sq hbD
  unfold addX
  have hL : (1 + m2 * ((a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) /
      (1 + m2 * r2 * a ^ 2 * b ^ 2)) ^ 2) * (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 =
      (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 +
        m2 * (a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2 := by
    have hden' : (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    calc
      (1 + m2 * ((a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) /
          (1 + m2 * r2 * a ^ 2 * b ^ 2)) ^ 2) * (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2
          = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 +
              m2 * (((a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2 /
                (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2) * (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2) := by
            rw [div_pow]; ring
      _ = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 +
              m2 * (a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2 := by
            rw [div_mul_cancel₀ _ hden']
  rw [hL]
  calc
    (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 +
        m2 * (a * Cq r2 b * Dq m2 b + b * Cq r2 a * Dq m2 a) ^ 2
        = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 +
            m2 * a ^ 2 * Cq r2 b ^ 2 * Dq m2 b ^ 2 +
            m2 * b ^ 2 * Cq r2 a ^ 2 * Dq m2 a ^ 2 +
            2 * m2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by ring
    _ = (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 +
            m2 * a ^ 2 * (1 - r2 * b ^ 2) * (1 + m2 * b ^ 2) +
            m2 * b ^ 2 * (1 - r2 * a ^ 2) * (1 + m2 * a ^ 2) +
            2 * m2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by rw [h1, h2, h3, h4]
    _ = (1 + m2 * a ^ 2) * (1 + m2 * b ^ 2) +
            m2 ^ 2 * a ^ 2 * b ^ 2 * (1 - r2 * a ^ 2) * (1 - r2 * b ^ 2) +
            2 * m2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by ring
    _ = Dq m2 a ^ 2 * Dq m2 b ^ 2 +
            m2 ^ 2 * a ^ 2 * b ^ 2 * Cq r2 a ^ 2 * Cq r2 b ^ 2 +
            2 * m2 * a * b * Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b := by rw [← h1, ← h2, ← h3, ← h4]
    _ = (Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) ^ 2 := by ring

private theorem hasDerivAt_addX_left {r2 m2 a b : ℂ}
    (haC : 1 - r2 * a ^ 2 ∈ Complex.slitPlane) (haD : 1 + m2 * a ^ 2 ∈ Complex.slitPlane)
    (hbC : 1 - r2 * b ^ 2 ≠ 0) (hbD : 1 + m2 * b ^ 2 ≠ 0)
    (hden : 1 + m2 * r2 * a ^ 2 * b ^ 2 ≠ 0)
    (hCq : Cq r2 (addX r2 m2 a b) =
      (Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) / (1 + m2 * r2 * a ^ 2 * b ^ 2))
    (hDq : Dq m2 (addX r2 m2 a b) =
      (Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) / (1 + m2 * r2 * a ^ 2 * b ^ 2)) :
    HasDerivAt (fun w => addX r2 m2 w b)
      (Cq r2 (addX r2 m2 a b) * Dq m2 (addX r2 m2 a b) / (Cq r2 a * Dq m2 a)) a := by
  have haC_ne : 1 - r2 * a ^ 2 ≠ 0 := Complex.slitPlane_ne_zero haC
  have haD_ne : 1 + m2 * a ^ 2 ≠ 0 := Complex.slitPlane_ne_zero haD
  have hCa_ne : Cq r2 a ≠ 0 := Complex.exp_ne_zero _
  have hDa_ne : Dq m2 a ≠ 0 := Complex.exp_ne_zero _
  have hCD_d : HasDerivAt (fun w => Cq r2 w * Dq m2 w)
      ((-(r2 * a) / Cq r2 a) * Dq m2 a + Cq r2 a * (m2 * a / Dq m2 a)) a :=
    (hasDerivAt_Cq haC).mul (hasDerivAt_Dq haD)
  have hnum_d := ((hasDerivAt_id a).mul_const (Cq r2 b * Dq m2 b)).add (hCD_d.const_mul b)
  have hden_d : HasDerivAt (fun w => 1 + m2 * r2 * w ^ 2 * b ^ 2)
      (2 * m2 * r2 * a * b ^ 2) a := by
    convert (((hasDerivAt_pow 2 a).const_mul (m2 * r2)).mul_const (b ^ 2)).const_add 1 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd := hnum_d.div hden_d hden
  convert hd using 1
  · funext w; unfold addX; dsimp; ring
  · rw [hCq, hDq]
    have h1 := Cq_sq haC_ne
    have h2 := Dq_sq haD_ne
    have h3 := Cq_sq hbC
    have h4 := Dq_sq hbD
    have hCD_ne : Cq r2 a * Dq m2 a ≠ 0 := mul_ne_zero hCa_ne hDa_ne
    have hnum_simp :
        (Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) *
          (Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) =
        ((1 * (Cq r2 b * Dq m2 b) +
          b * ((-(r2 * a) / Cq r2 a) * Dq m2 a + Cq r2 a * (m2 * a / Dq m2 a))) *
            (1 + m2 * r2 * a ^ 2 * b ^ 2) -
          (a * (Cq r2 b * Dq m2 b) + b * (Cq r2 a * Dq m2 a)) *
            (2 * m2 * r2 * a * b ^ 2)) * (Cq r2 a * Dq m2 a) := by
      have hr : ((-(r2 * a) / Cq r2 a) * Dq m2 a + Cq r2 a * (m2 * a / Dq m2 a)) *
          (Cq r2 a * Dq m2 a) = a * (m2 * Cq r2 a ^ 2 - r2 * Dq m2 a ^ 2) := by
        field_simp [hCa_ne, hDa_ne]; ring
      have hl : (Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) *
          (Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) =
          (1 - m2 * r2 * a ^ 2 * b ^ 2) * (Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b) +
            a * b * (m2 * Cq r2 a ^ 2 * Cq r2 b ^ 2 - r2 * Dq m2 a ^ 2 * Dq m2 b ^ 2) := by
        ring
      have hrr : ((1 * (Cq r2 b * Dq m2 b) +
          b * ((-(r2 * a) / Cq r2 a) * Dq m2 a + Cq r2 a * (m2 * a / Dq m2 a))) *
            (1 + m2 * r2 * a ^ 2 * b ^ 2) -
          (a * (Cq r2 b * Dq m2 b) + b * (Cq r2 a * Dq m2 a)) *
            (2 * m2 * r2 * a * b ^ 2)) * (Cq r2 a * Dq m2 a) =
          (1 - m2 * r2 * a ^ 2 * b ^ 2) * (Cq r2 a * Cq r2 b * Dq m2 a * Dq m2 b) +
            b * (1 + m2 * r2 * a ^ 2 * b ^ 2) *
              (((-(r2 * a) / Cq r2 a) * Dq m2 a + Cq r2 a * (m2 * a / Dq m2 a)) *
                (Cq r2 a * Dq m2 a)) -
            2 * m2 * r2 * a * b ^ 3 * (Cq r2 a ^ 2 * Dq m2 a ^ 2) := by
        ring
      rw [hl, hrr, hr, h1, h2, h3, h4]
      ring
    have hgoal_eq :
        ((Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) / (1 + m2 * r2 * a ^ 2 * b ^ 2) *
          ((Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) / (1 + m2 * r2 * a ^ 2 * b ^ 2))) /
          (Cq r2 a * Dq m2 a) =
        ((1 * (Cq r2 b * Dq m2 b) +
          b * ((-(r2 * a) / Cq r2 a) * Dq m2 a + Cq r2 a * (m2 * a / Dq m2 a))) *
            (1 + m2 * r2 * a ^ 2 * b ^ 2) -
          (a * (Cq r2 b * Dq m2 b) + b * (Cq r2 a * Dq m2 a)) *
            (2 * m2 * r2 * a * b ^ 2)) / (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 := by
      rw [div_mul_div_comm, div_div, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hden hden) hCD_ne) (pow_ne_zero 2 hden)]
      linear_combination (1 + m2 * r2 * a ^ 2 * b ^ 2) ^ 2 * hnum_simp
    exact (by simpa only [Pi.add_apply, id_eq] using hgoal_eq)

private theorem goodFF_pair_def_and_radii (r2 m2 : ℂ) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧
      (∀ a ∈ Metric.ball (0 : ℂ) δ₁, ∀ b ∈ Metric.ball (0 : ℂ) δ₁,
        (1 - r2 * a ^ 2 ∈ Complex.slitPlane) ∧
        (1 + m2 * a ^ 2 ∈ Complex.slitPlane) ∧
        (1 - r2 * b ^ 2 ∈ Complex.slitPlane) ∧
        (1 + m2 * b ^ 2 ∈ Complex.slitPlane) ∧
        (1 + m2 * r2 * a ^ 2 * b ^ 2 ≠ 0) ∧
        (1 - r2 * addX r2 m2 a b ^ 2 ∈ Complex.slitPlane) ∧
        (1 + m2 * addX r2 m2 a b ^ 2 ∈ Complex.slitPlane) ∧
        0 < (Cq r2 (addX r2 m2 a b)).re ∧
        0 < (Dq m2 (addX r2 m2 a b)).re ∧
        0 < ((Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) /
          (1 + m2 * r2 * a ^ 2 * b ^ 2)).re ∧
        0 < ((Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) /
          (1 + m2 * r2 * a ^ 2 * b ^ 2)).re) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) δ₂, ∀ b ∈ Metric.ball (0 : ℂ) δ₂,
        subX r2 m2 a b ∈ Metric.ball (0 : ℂ) δ₁) := by
  have hC0 : ContinuousAt (Cq r2) 0 :=
    (analyticAt_Cq (r2 := r2) (x := 0) (by simp [Complex.one_mem_slitPlane])).continuousAt
  have hD0 : ContinuousAt (Dq m2) 0 :=
    (analyticAt_Dq (m2 := m2) (x := 0) (by simp [Complex.one_mem_slitPlane])).continuousAt
  have hC1 : ContinuousAt (fun q : ℂ × ℂ => Cq r2 q.1) (0, 0) :=
    ContinuousAt.comp (g := Cq r2) (f := Prod.fst) (x := ((0 : ℂ), (0 : ℂ))) hC0 continuousAt_fst
  have hC2 : ContinuousAt (fun q : ℂ × ℂ => Cq r2 q.2) (0, 0) :=
    ContinuousAt.comp (g := Cq r2) (f := Prod.snd) (x := ((0 : ℂ), (0 : ℂ))) hC0 continuousAt_snd
  have hD1 : ContinuousAt (fun q : ℂ × ℂ => Dq m2 q.1) (0, 0) :=
    ContinuousAt.comp (g := Dq m2) (f := Prod.fst) (x := ((0 : ℂ), (0 : ℂ))) hD0 continuousAt_fst
  have hD2 : ContinuousAt (fun q : ℂ × ℂ => Dq m2 q.2) (0, 0) :=
    ContinuousAt.comp (g := Dq m2) (f := Prod.snd) (x := ((0 : ℂ), (0 : ℂ))) hD0 continuousAt_snd
  have hden_c : ContinuousAt (fun q : ℂ × ℂ => 1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2) (0, 0) :=
    continuousAt_const.add
      ((continuousAt_const.mul (continuousAt_fst.pow 2)).mul (continuousAt_snd.pow 2))
  have hadd_c : ContinuousAt (fun q : ℂ × ℂ => addX r2 m2 q.1 q.2) (0, 0) :=
    (((continuousAt_fst.mul hC2).mul hD2).add ((continuousAt_snd.mul hC1).mul hD1)).div
      hden_c (by norm_num)
  have hadd0 : addX r2 m2 0 0 = 0 := addX_zero_left r2 m2 0
  have hCs_nhds : {a : ℂ | 1 - r2 * a ^ 2 ∈ Complex.slitPlane} ∈ nhds (0 : ℂ) :=
    (Complex.isOpen_slitPlane.preimage
      (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).mem_nhds
      (by simp [Complex.one_mem_slitPlane])
  have hDs_nhds : {a : ℂ | 1 + m2 * a ^ 2 ∈ Complex.slitPlane} ∈ nhds (0 : ℂ) :=
    (Complex.isOpen_slitPlane.preimage
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).mem_nhds
      (by simp [Complex.one_mem_slitPlane])
  have hgood_nhds : {q : ℂ × ℂ |
      (1 - r2 * q.1 ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * q.1 ^ 2 ∈ Complex.slitPlane) ∧
      (1 - r2 * q.2 ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * q.2 ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2 ≠ 0) ∧
      (1 - r2 * addX r2 m2 q.1 q.2 ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * addX r2 m2 q.1 q.2 ^ 2 ∈ Complex.slitPlane) ∧
      0 < (Cq r2 (addX r2 m2 q.1 q.2)).re ∧
      0 < (Dq m2 (addX r2 m2 q.1 q.2)).re ∧
      0 < ((Cq r2 q.1 * Cq r2 q.2 - r2 * q.1 * q.2 * Dq m2 q.1 * Dq m2 q.2) /
        (1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2)).re ∧
      0 < ((Dq m2 q.1 * Dq m2 q.2 + m2 * q.1 * q.2 * Cq r2 q.1 * Cq r2 q.2) /
        (1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2)).re} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
    have p1 : {q : ℂ × ℂ | 1 - r2 * q.1 ^ 2 ∈ Complex.slitPlane} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
      change Prod.fst ⁻¹' {a | 1 - r2 * a ^ 2 ∈ Complex.slitPlane} ∈ _
      exact continuousAt_fst.preimage_mem_nhds hCs_nhds
    have p2 : {q : ℂ × ℂ | 1 + m2 * q.1 ^ 2 ∈ Complex.slitPlane} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
      change Prod.fst ⁻¹' {a | 1 + m2 * a ^ 2 ∈ Complex.slitPlane} ∈ _
      exact continuousAt_fst.preimage_mem_nhds hDs_nhds
    have p3 : {q : ℂ × ℂ | 1 - r2 * q.2 ^ 2 ∈ Complex.slitPlane} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
      change Prod.snd ⁻¹' {a | 1 - r2 * a ^ 2 ∈ Complex.slitPlane} ∈ _
      exact continuousAt_snd.preimage_mem_nhds hCs_nhds
    have p4 : {q : ℂ × ℂ | 1 + m2 * q.2 ^ 2 ∈ Complex.slitPlane} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
      change Prod.snd ⁻¹' {a | 1 + m2 * a ^ 2 ∈ Complex.slitPlane} ∈ _
      exact continuousAt_snd.preimage_mem_nhds hDs_nhds
    have p5 : {q : ℂ × ℂ | 1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2 ≠ 0} ∈ nhds ((0 : ℂ), (0 : ℂ)) :=
      hden_c.preimage_mem_nhds (isOpen_ne.mem_nhds (by norm_num))
    have p6 : {q : ℂ × ℂ | 1 - r2 * addX r2 m2 q.1 q.2 ^ 2 ∈ Complex.slitPlane} ∈
        nhds ((0 : ℂ), (0 : ℂ)) := by
      change (fun q : ℂ × ℂ => addX r2 m2 q.1 q.2) ⁻¹' {a | 1 - r2 * a ^ 2 ∈ Complex.slitPlane} ∈ _
      exact hadd_c.preimage_mem_nhds (by simpa [hadd0] using hCs_nhds)
    have p7 : {q : ℂ × ℂ | 1 + m2 * addX r2 m2 q.1 q.2 ^ 2 ∈ Complex.slitPlane} ∈
        nhds ((0 : ℂ), (0 : ℂ)) := by
      change (fun q : ℂ × ℂ => addX r2 m2 q.1 q.2) ⁻¹' {a | 1 + m2 * a ^ 2 ∈ Complex.slitPlane} ∈ _
      exact hadd_c.preimage_mem_nhds (by simpa [hadd0] using hDs_nhds)
    have hCadd_c : ContinuousAt (fun q : ℂ × ℂ => Cq r2 (addX r2 m2 q.1 q.2)) (0, 0) :=
      ContinuousAt.comp (g := Cq r2) (f := fun q : ℂ × ℂ => addX r2 m2 q.1 q.2)
        (x := ((0 : ℂ), (0 : ℂ))) (by simpa [hadd0] using hC0) hadd_c
    have hDadd_c : ContinuousAt (fun q : ℂ × ℂ => Dq m2 (addX r2 m2 q.1 q.2)) (0, 0) :=
      ContinuousAt.comp (g := Dq m2) (f := fun q : ℂ × ℂ => addX r2 m2 q.1 q.2)
        (x := ((0 : ℂ), (0 : ℂ))) (by simpa [hadd0] using hD0) hadd_c
    have p8 : {q : ℂ × ℂ | 0 < (Cq r2 (addX r2 m2 q.1 q.2)).re} ∈ nhds ((0 : ℂ), (0 : ℂ)) :=
      (Complex.continuous_re.continuousAt.comp hCadd_c).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [hadd0, Cq_zero]))
    have p9 : {q : ℂ × ℂ | 0 < (Dq m2 (addX r2 m2 q.1 q.2)).re} ∈ nhds ((0 : ℂ), (0 : ℂ)) :=
      (Complex.continuous_re.continuousAt.comp hDadd_c).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [hadd0, Dq_zero]))
    have hCR_c : ContinuousAt (fun q : ℂ × ℂ =>
        (Cq r2 q.1 * Cq r2 q.2 - r2 * q.1 * q.2 * Dq m2 q.1 * Dq m2 q.2) /
          (1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2)) (0, 0) :=
      ((hC1.mul hC2).sub ((((continuousAt_const.mul continuousAt_fst).mul continuousAt_snd).mul
        hD1).mul hD2)).div hden_c (by norm_num)
    have hDR_c : ContinuousAt (fun q : ℂ × ℂ =>
        (Dq m2 q.1 * Dq m2 q.2 + m2 * q.1 * q.2 * Cq r2 q.1 * Cq r2 q.2) /
          (1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2)) (0, 0) :=
      ((hD1.mul hD2).add ((((continuousAt_const.mul continuousAt_fst).mul continuousAt_snd).mul
        hC1).mul hC2)).div hden_c (by norm_num)
    have p10 : {q : ℂ × ℂ | 0 < ((Cq r2 q.1 * Cq r2 q.2 - r2 * q.1 * q.2 * Dq m2 q.1 * Dq m2 q.2) /
        (1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2)).re} ∈ nhds ((0 : ℂ), (0 : ℂ)) :=
      (Complex.continuous_re.continuousAt.comp hCR_c).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [Cq_zero, Dq_zero]))
    have p11 : {q : ℂ × ℂ | 0 < ((Dq m2 q.1 * Dq m2 q.2 + m2 * q.1 * q.2 * Cq r2 q.1 * Cq r2 q.2) /
        (1 + m2 * r2 * q.1 ^ 2 * q.2 ^ 2)).re} ∈ nhds ((0 : ℂ), (0 : ℂ)) :=
      (Complex.continuous_re.continuousAt.comp hDR_c).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [Cq_zero, Dq_zero]))
    filter_upwards [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] with
      q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  have hsub_c : ContinuousAt (fun q : ℂ × ℂ => subX r2 m2 q.1 q.2) (0, 0) := by
    have hneg : ContinuousAt (fun q : ℂ × ℂ => (q.1, -q.2)) (0, 0) :=
      continuousAt_fst.prodMk continuousAt_snd.neg
    have hval : ((0 : ℂ), -(0 : ℂ)) = (0, 0) := by simp
    exact ContinuousAt.comp (g := fun q : ℂ × ℂ => addX r2 m2 q.1 q.2)
      (f := fun q : ℂ × ℂ => (q.1, -q.2)) (x := ((0 : ℂ), (0 : ℂ)))
      (by simpa [hval] using hadd_c) hneg
  have hsub_ball : {q : ℂ × ℂ | subX r2 m2 q.1 q.2 ∈ Metric.ball (0 : ℂ) δ₁} ∈
      nhds ((0 : ℂ), (0 : ℂ)) :=
    hsub_c.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [subX_self, hδ₁_pos]))
  obtain ⟨δ₂', hδ₂'_pos, hδ₂'⟩ := Metric.mem_nhds_iff.mp hsub_ball
  let δ₂ := min δ₁ δ₂'
  refine ⟨δ₁, δ₂, hδ₁_pos, lt_min hδ₁_pos hδ₂'_pos, min_le_left _ _, ?_, ?_⟩
  · intro a ha b hb
    have hmem : (a, b) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Metric.mem_ball] using ha, by simpa [Metric.mem_ball] using hb⟩
    exact hδ₁ hmem
  · intro a ha b hb
    have h1 : ‖a‖ < δ₂ := by simpa [Metric.mem_ball, dist_zero_right] using ha
    have h2 : ‖b‖ < δ₂ := by simpa [Metric.mem_ball, dist_zero_right] using hb
    have hmem : (a, b) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) δ₂' := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_zero_right] using lt_of_lt_of_le h1 (min_le_right _ _),
        by simpa [dist_zero_right] using lt_of_lt_of_le h2 (min_le_right _ _)⟩
    exact hδ₂' hmem

/-! ### Universal eight-vertex B gate and the 12 homogeneous Yang–Baxter identities -/

private def ffGate (ap am o cp cm d : ℂ) : Bond := fun s t =>
  match s 0, s 1, t 0, t 1 with
  | 0, 0, 0, 0 => ap
  | 1, 1, 1, 1 => am
  | 0, 1, 0, 1 => o
  | 1, 0, 1, 0 => o
  | 0, 1, 1, 0 => cm
  | 1, 0, 0, 1 => cp
  | 0, 0, 1, 1 => d
  | 1, 1, 0, 0 => d
  | _, _, _, _ => 0

private theorem ffLeft_action (ap am o cp cm d : ℂ) (M : Triple)
    (i j k : Fin 2) (t : Fin 3 → Fin 2) :
    (leftBond (ffGate ap am o cp cm d) * M) ![i, j, k] t =
      match i, j with
      | 0, 0 => ap * M ![0, 0, k] t + d * M ![1, 1, k] t
      | 0, 1 => o * M ![0, 1, k] t + cm * M ![1, 0, k] t
      | 1, 0 => cp * M ![0, 1, k] t + o * M ![1, 0, k] t
      | 1, 1 => d * M ![0, 0, k] t + am * M ![1, 1, k] t := by
  have hsum : ∀ f : (Fin 3 → Fin 2) → ℂ,
      ∑ r : Fin 3 → Fin 2, f r = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
    intro f
    let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2]
        invFun := fun r => (r 0, r 1, r 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun r => funext fun u => by fin_cases u <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]; rfl
  rw [Matrix.mul_apply, hsum]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, leftBond_apply, ffGate]

private theorem ffRight_action (ap am o cp cm d : ℂ) (M : Triple)
    (i j k : Fin 2) (t : Fin 3 → Fin 2) :
    (rightBond (ffGate ap am o cp cm d) * M) ![i, j, k] t =
      match j, k with
      | 0, 0 => ap * M ![i, 0, 0] t + d * M ![i, 1, 1] t
      | 0, 1 => o * M ![i, 0, 1] t + cm * M ![i, 1, 0] t
      | 1, 0 => cp * M ![i, 0, 1] t + o * M ![i, 1, 0] t
      | 1, 1 => d * M ![i, 0, 0] t + am * M ![i, 1, 1] t := by
  have hsum : ∀ f : (Fin 3 → Fin 2) → ℂ,
      ∑ r : Fin 3 → Fin 2, f r = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
    intro f
    let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2]
        invFun := fun r => (r 0, r 1, r 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun r => funext fun u => by fin_cases u <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]; rfl
  rw [Matrix.mul_apply, hsum]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, rightBond_apply, ffGate]

private theorem ffGate_braid_of_eqs
    (ap1 am1 o1 cp1 cm1 d1 ap2 am2 o2 cp2 cm2 d2 ap3 am3 o3 cp3 cm3 d3 : ℂ)
    (e1 : am1 * am2 * d3 - am3 * o1 * d2 + ap3 * o2 * d1 - cm1 * cm2 * d3 = 0)
    (e2 : am1 * o2 * am3 - o1 * am2 * o3 + ap2 * d1 * d3 - o2 * cm3 * cp1 = 0)
    (e3 : am1 * cm2 * o3 - am2 * cm1 * o3 - o1 * o2 * cm3 + cp3 * d1 * d2 = 0)
    (e4 : am1 * cm3 * d2 - am3 * cp1 * d2 - o1 * cm2 * d3 + cp2 * o3 * d1 = 0)
    (e5 : am1 * o3 * d2 - am2 * am3 * d1 - ap1 * o2 * d3 + cp2 * cp3 * d1 = 0)
    (e6 : am1 * o2 * d3 - ap1 * o3 * d2 + ap2 * ap3 * d1 - cm2 * cm3 * d1 = 0)
    (e7 : am2 * cp3 * o1 - am3 * cp2 * o1 - cm1 * d2 * d3 + o2 * o3 * cp1 = 0)
    (e8 : am2 * d1 * d3 + ap1 * o2 * ap3 - o1 * ap2 * o3 - o2 * cm1 * cp3 = 0)
    (e9 : am3 * o2 * d1 + ap1 * ap2 * d3 - ap3 * o1 * d2 - cp1 * cp2 * d3 = 0)
    (e10 : ap1 * cp2 * o3 - ap2 * cp1 * o3 + cm3 * d1 * d2 - o1 * o2 * cp3 = 0)
    (e11 : ap1 * cp3 * d2 - ap3 * cm1 * d2 + cm2 * o3 * d1 - cp2 * o1 * d3 = 0)
    (e12 : ap2 * cm3 * o1 - ap3 * cm2 * o1 + o2 * o3 * cm1 - cp1 * d2 * d3 = 0) :
    rightBond (ffGate ap1 am1 o1 cp1 cm1 d1) * leftBond (ffGate ap2 am2 o2 cp2 cm2 d2) *
        rightBond (ffGate ap3 am3 o3 cp3 cm3 d3) =
      leftBond (ffGate ap3 am3 o3 cp3 cm3 d3) * rightBond (ffGate ap2 am2 o2 cp2 cm2 d2) *
        leftBond (ffGate ap1 am1 o1 cp1 cm1 d1) := by
  have action (M : Triple) :
      rightBond (ffGate ap1 am1 o1 cp1 cm1 d1) *
        (leftBond (ffGate ap2 am2 o2 cp2 cm2 d2) *
          (rightBond (ffGate ap3 am3 o3 cp3 cm3 d3) * M)) =
      leftBond (ffGate ap3 am3 o3 cp3 cm3 d3) *
        (rightBond (ffGate ap2 am2 o2 cp2 cm2 d2) *
          (leftBond (ffGate ap1 am1 o1 cp1 cm1 d1) * M)) := by
    ext x y
    obtain ⟨i, j, k, rfl⟩ : ∃ i j k, x = ![i, j, k] :=
      ⟨x 0, x 1, x 2, funext fun r => by fin_cases r <;> rfl⟩
    simp only [ffLeft_action, ffRight_action]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only []
    · linear_combination e9 * M ![0, 1, 1] y + e11 * M ![1, 0, 1] y - e6 * M ![1, 1, 0] y
    · linear_combination -e8 * M ![0, 0, 1] y + e12 * M ![0, 1, 0] y - e1 * M ![1, 1, 1] y
    · linear_combination -e10 * M ![0, 0, 1] y - e12 * M ![1, 0, 0] y - e4 * M ![1, 1, 1] y
    · linear_combination e6 * M ![0, 0, 0] y + e2 * M ![0, 1, 1] y + e3 * M ![1, 0, 1] y
    · linear_combination e10 * M ![0, 1, 0] y + e8 * M ![1, 0, 0] y - e5 * M ![1, 1, 1] y
    · linear_combination -e11 * M ![0, 0, 0] y - e7 * M ![0, 1, 1] y - e3 * M ![1, 1, 0] y
    · linear_combination -e9 * M ![0, 0, 0] y + e7 * M ![1, 0, 1] y - e2 * M ![1, 1, 0] y
    · linear_combination e5 * M ![0, 0, 1] y + e4 * M ![0, 1, 0] y + e1 * M ![1, 0, 0] y
  simpa only [mul_one, Matrix.mul_assoc] using action 1

set_option maxHeartbeats 800000 in
-- Expanding the 12 homogeneous 8vB braid identities (84–124 terms each) exceeds the default limit.
private theorem ffGate_homog_braid
    (X1 X3 C1 D1 C3 D3 ch1 sh1 ch3 sh3 Ap1 Am1 γ : ℂ)
    (hC1 : C1 ^ 2 = 1 - (Ap1 ^ 2 - Am1 ^ 2) * X1 ^ 2)
    (hD1 : D1 ^ 2 = 1 + 4 * γ ^ 2 * X1 ^ 2)
    (hC3 : C3 ^ 2 = 1 - (Ap1 ^ 2 - Am1 ^ 2) * X3 ^ 2)
    (hD3 : D3 ^ 2 = 1 + 4 * γ ^ 2 * X3 ^ 2)
    (hch1 : ch1 ^ 2 = 1 + sh1 ^ 2)
    (hch3 : ch3 ^ 2 = 1 + sh3 ^ 2) :
    let m2 := 4 * γ ^ 2
    let r2 := Ap1 ^ 2 - Am1 ^ 2
    let den := 1 + m2 * r2 * X1 ^ 2 * X3 ^ 2
    let X2 := X1 * C3 * D3 + X3 * C1 * D1
    let C2 := C1 * C3 - r2 * X1 * X3 * D1 * D3
    let D2 := D1 * D3 + m2 * X1 * X3 * C1 * C3
    let ch2 := ch1 * ch3 + sh1 * sh3
    let sh2 := sh1 * ch3 + ch1 * sh3
    let Ap2 := Ap1 * ch3 - Am1 * sh3
    let Am2 := Am1 * ch3 - Ap1 * sh3
    let Ap3 := Ap2 * ch1 - Am2 * sh1
    let Am3 := Am2 * ch1 - Ap2 * sh1
    let F1 := ffGate (ch1 * C1 + Complex.I * Ap1 * X1 * D1) (ch1 * C1 - Complex.I * Ap1 * X1 * D1)
      D1 (Complex.I * Am1 * X1 * D1 + sh1 * C1) (Complex.I * Am1 * X1 * D1 - sh1 * C1)
      (2 * Complex.I * γ * X1 * C1)
    let F2 := ffGate (ch2 * C2 * den + Complex.I * Ap2 * X2 * D2)
      (ch2 * C2 * den - Complex.I * Ap2 * X2 * D2) (D2 * den)
      (Complex.I * Am2 * X2 * D2 + sh2 * C2 * den)
      (Complex.I * Am2 * X2 * D2 - sh2 * C2 * den) (2 * Complex.I * γ * X2 * C2)
    let F3 := ffGate (ch3 * C3 + Complex.I * Ap3 * X3 * D3) (ch3 * C3 - Complex.I * Ap3 * X3 * D3)
      D3 (Complex.I * Am3 * X3 * D3 + sh3 * C3) (Complex.I * Am3 * X3 * D3 - sh3 * C3)
      (2 * Complex.I * γ * X3 * C3)
    rightBond F1 * leftBond F2 * rightBond F3 = leftBond F3 * rightBond F2 * leftBond F1 := by
  have hC1_3 : C1 ^ 3 = C1 * (1 - (Ap1 ^ 2 - Am1 ^ 2) * X1 ^ 2) := by rw [pow_succ, hC1]; ring
  have hD1_3 : D1 ^ 3 = D1 * (1 + 4 * γ ^ 2 * X1 ^ 2) := by rw [pow_succ, hD1]; ring
  have hC3_3 : C3 ^ 3 = C3 * (1 - (Ap1 ^ 2 - Am1 ^ 2) * X3 ^ 2) := by rw [pow_succ, hC3]; ring
  have hD3_3 : D3 ^ 3 = D3 * (1 + 4 * γ ^ 2 * X3 ^ 2) := by rw [pow_succ, hD3]; ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  dsimp only
  apply ffGate_braid_of_eqs
  all_goals
    ring_nf
    simp only [hC1_3, hC1, hD1_3, hD1, hC3_3, hC3, hD3_3, hD3,
      hch1, hch3, hI3, Complex.I_sq]
    ring

/-! ### The analytic free-fermion witness and its properties -/

private def ffCoreScaled (Jp γ D h : ℂ) (p : ℂ × ℂ) : Bond :=
  let r2 := h ^ 2 - 4 * Jp ^ 2
  let m2 := 4 * γ ^ 2
  let X := subX r2 m2 p.1 p.2
  let C := Cq r2 X
  let DqX := Dq m2 X
  let ch := Complex.cosh (2 * D * (p.1 - p.2))
  let sh := Complex.sinh (2 * D * (p.1 - p.2))
  let Ap := h * Complex.cosh (2 * D * (p.1 + p.2)) + 2 * Jp * Complex.sinh (2 * D * (p.1 + p.2))
  let Am := 2 * Jp * Complex.cosh (2 * D * (p.1 + p.2)) + h * Complex.sinh (2 * D * (p.1 + p.2))
  ffGate (ch * C + Complex.I * Ap * X * DqX) (ch * C - Complex.I * Ap * X * DqX) DqX
    (Complex.I * Am * X * DqX + sh * C) (Complex.I * Am * X * DqX - sh * C)
    (2 * Complex.I * γ * X * C)

private def ffBraid (Jp γ D h : ℂ) (p : ℂ × ℂ) : Bond :=
  let r2 := h ^ 2 - 4 * Jp ^ 2
  let m2 := 4 * γ ^ 2
  (Dq m2 (subX r2 m2 p.1 p.2))⁻¹ • ffCoreScaled Jp γ D h p

private theorem ffGate_eq_pauli (ap am o cp cm d : ℂ) :
    ffGate ap am o cp cm d =
      ((ap + am + 2 * o) / 4) • (1 : Bond) +
      ((ap + am - 2 * o) / 4) • PauliString.toOp ![Pauli.Z, Pauli.Z] +
      ((ap - am) / 4) • (Op.site Pauli.Z.matrix 0 + Op.site Pauli.Z.matrix 1) +
      ((cp + cm + 2 * d) / 4) • PauliString.toOp ![Pauli.X, Pauli.X] +
      ((cp + cm - 2 * d) / 4) • PauliString.toOp ![Pauli.Y, Pauli.Y] +
      ((cm - cp) / (4 * Complex.I)) •
        (PauliString.toOp ![Pauli.X, Pauli.Y] - PauliString.toOp ![Pauli.Y, Pauli.X]) := by
  ext s t
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = ![i, j] := ⟨s 0, s 1, funext fun r => by fin_cases r <;> rfl⟩
  obtain ⟨k, l, rfl⟩ : ∃ k l, t = ![k, l] := ⟨t 0, t 1, funext fun r => by fin_cases r <;> rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [ffGate, PauliString.toOp, Op.site, Pauli.matrix, Fin.prod_univ_two,
      funext_iff, Fin.forall_fin_succ] <;>
    field_simp [Complex.I_ne_zero] <;>
    ring_nf

private theorem ffBraid_regular (Jp γ D h z : ℂ) : ffBraid Jp γ D h (z, z) = 1 := by
  simp only [ffBraid, ffCoreScaled, subX_self, Cq_zero, Dq_zero, sub_self, mul_zero,
    Complex.cosh_zero, Complex.sinh_zero, inv_one, one_smul, add_zero, sub_zero, mul_one]
  ext s t
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = ![i, j] := ⟨s 0, s 1, funext fun r => by fin_cases r <;> rfl⟩
  obtain ⟨k, l, rfl⟩ : ∃ k l, t = ![k, l] := ⟨t 0, t 1, funext fun r => by fin_cases r <;> rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [ffGate, funext_iff, Fin.forall_fin_succ]

private theorem ffBraid_analytic (Jp γ D h : ℂ) {p : ℂ × ℂ}
    (h1C : 1 - (h ^ 2 - 4 * Jp ^ 2) * p.1 ^ 2 ∈ Complex.slitPlane)
    (h1D : 1 + 4 * γ ^ 2 * p.1 ^ 2 ∈ Complex.slitPlane)
    (h2C : 1 - (h ^ 2 - 4 * Jp ^ 2) * p.2 ^ 2 ∈ Complex.slitPlane)
    (h2D : 1 + 4 * γ ^ 2 * p.2 ^ 2 ∈ Complex.slitPlane)
    (hden : 1 + 4 * γ ^ 2 * (h ^ 2 - 4 * Jp ^ 2) * p.1 ^ 2 * p.2 ^ 2 ≠ 0)
    (hXC : 1 - (h ^ 2 - 4 * Jp ^ 2) * subX (h ^ 2 - 4 * Jp ^ 2) (4 * γ ^ 2) p.1 p.2 ^ 2 ∈
      Complex.slitPlane)
    (hXD : 1 + 4 * γ ^ 2 * subX (h ^ 2 - 4 * Jp ^ 2) (4 * γ ^ 2) p.1 p.2 ^ 2 ∈
      Complex.slitPlane) :
    AnalyticAt ℂ (ffBraid Jp γ D h) p := by
  set r2 := h ^ 2 - 4 * Jp ^ 2
  set m2 := 4 * γ ^ 2
  have hC1 : AnalyticAt ℂ (fun q : ℂ × ℂ => Cq r2 q.1) p :=
    AnalyticAt.comp (g := Cq r2) (f := Prod.fst) (analyticAt_Cq h1C) analyticAt_fst
  have hD1 : AnalyticAt ℂ (fun q : ℂ × ℂ => Dq m2 q.1) p :=
    AnalyticAt.comp (g := Dq m2) (f := Prod.fst) (analyticAt_Dq h1D) analyticAt_fst
  have hC2 : AnalyticAt ℂ (fun q : ℂ × ℂ => Cq r2 (-q.2)) p :=
    AnalyticAt.comp (g := Cq r2) (f := fun q : ℂ × ℂ => -q.2)
      (analyticAt_Cq (by simpa using h2C)) analyticAt_snd.neg
  have hD2 : AnalyticAt ℂ (fun q : ℂ × ℂ => Dq m2 (-q.2)) p :=
    AnalyticAt.comp (g := Dq m2) (f := fun q : ℂ × ℂ => -q.2)
      (analyticAt_Dq (by simpa using h2D)) analyticAt_snd.neg
  have hden_a : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + m2 * r2 * q.1 ^ 2 * (-q.2) ^ 2) p :=
    analyticAt_const.add
      ((analyticAt_const.mul (analyticAt_fst.pow 2)).mul (analyticAt_snd.neg.pow 2))
  have hX : AnalyticAt ℂ (fun q : ℂ × ℂ => subX r2 m2 q.1 q.2) p :=
    (((analyticAt_fst.mul hC2).mul hD2).add ((analyticAt_snd.neg.mul hC1).mul hD1)).div
      hden_a (by simpa using hden)
  have hCX : AnalyticAt ℂ (fun q : ℂ × ℂ => Cq r2 (subX r2 m2 q.1 q.2)) p :=
    AnalyticAt.comp (g := Cq r2) (f := fun q : ℂ × ℂ => subX r2 m2 q.1 q.2)
      (analyticAt_Cq hXC) hX
  have hDX : AnalyticAt ℂ (fun q : ℂ × ℂ => Dq m2 (subX r2 m2 q.1 q.2)) p :=
    AnalyticAt.comp (g := Dq m2) (f := fun q : ℂ × ℂ => subX r2 m2 q.1 q.2)
      (analyticAt_Dq hXD) hX
  have hdm : AnalyticAt ℂ (fun q : ℂ × ℂ => 2 * D * (q.1 - q.2)) p :=
    analyticAt_const.mul (analyticAt_fst.sub analyticAt_snd)
  have hdp : AnalyticAt ℂ (fun q : ℂ × ℂ => 2 * D * (q.1 + q.2)) p :=
    analyticAt_const.mul (analyticAt_fst.add analyticAt_snd)
  have hch : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.cosh (2 * D * (q.1 - q.2))) p :=
    AnalyticAt.comp (g := Complex.cosh) (f := fun q : ℂ × ℂ => 2 * D * (q.1 - q.2))
      Complex.analyticAt_cosh hdm
  have hsh : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.sinh (2 * D * (q.1 - q.2))) p :=
    AnalyticAt.comp (g := Complex.sinh) (f := fun q : ℂ × ℂ => 2 * D * (q.1 - q.2))
      Complex.analyticAt_sinh hdm
  have hchp : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.cosh (2 * D * (q.1 + q.2))) p :=
    AnalyticAt.comp (g := Complex.cosh) (f := fun q : ℂ × ℂ => 2 * D * (q.1 + q.2))
      Complex.analyticAt_cosh hdp
  have hshp : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.sinh (2 * D * (q.1 + q.2))) p :=
    AnalyticAt.comp (g := Complex.sinh) (f := fun q : ℂ × ℂ => 2 * D * (q.1 + q.2))
      Complex.analyticAt_sinh hdp
  have hAp := ((analyticAt_const (v := h)).mul hchp).add ((analyticAt_const (v := 2 * Jp)).mul hshp)
  have hAm := ((analyticAt_const (v := 2 * Jp)).mul hchp).add ((analyticAt_const (v := h)).mul hshp)
  have hap := (hch.mul hCX).add ((((analyticAt_const (v := Complex.I)).mul hAp).mul hX).mul hDX)
  have ham := (hch.mul hCX).sub ((((analyticAt_const (v := Complex.I)).mul hAp).mul hX).mul hDX)
  have hcp := ((((analyticAt_const (v := Complex.I)).mul hAm).mul hX).mul hDX).add (hsh.mul hCX)
  have hcm := ((((analyticAt_const (v := Complex.I)).mul hAm).mul hX).mul hDX).sub (hsh.mul hCX)
  have hd := ((analyticAt_const (v := 2 * Complex.I * γ)).mul hX).mul hCX
  have hgate : AnalyticAt ℂ (ffCoreScaled Jp γ D h) p := by
    let ap_f : ℂ × ℂ → ℂ := fun q =>
      Complex.cosh (2 * D * (q.1 - q.2)) * Cq r2 (subX r2 m2 q.1 q.2) +
        Complex.I * (h * Complex.cosh (2 * D * (q.1 + q.2)) +
          2 * Jp * Complex.sinh (2 * D * (q.1 + q.2))) *
          subX r2 m2 q.1 q.2 * Dq m2 (subX r2 m2 q.1 q.2)
    let am_f : ℂ × ℂ → ℂ := fun q =>
      Complex.cosh (2 * D * (q.1 - q.2)) * Cq r2 (subX r2 m2 q.1 q.2) -
        Complex.I * (h * Complex.cosh (2 * D * (q.1 + q.2)) +
          2 * Jp * Complex.sinh (2 * D * (q.1 + q.2))) *
          subX r2 m2 q.1 q.2 * Dq m2 (subX r2 m2 q.1 q.2)
    let cp_f : ℂ × ℂ → ℂ := fun q =>
      Complex.I * (2 * Jp * Complex.cosh (2 * D * (q.1 + q.2)) +
          h * Complex.sinh (2 * D * (q.1 + q.2))) *
          subX r2 m2 q.1 q.2 * Dq m2 (subX r2 m2 q.1 q.2) +
        Complex.sinh (2 * D * (q.1 - q.2)) * Cq r2 (subX r2 m2 q.1 q.2)
    let cm_f : ℂ × ℂ → ℂ := fun q =>
      Complex.I * (2 * Jp * Complex.cosh (2 * D * (q.1 + q.2)) +
          h * Complex.sinh (2 * D * (q.1 + q.2))) *
          subX r2 m2 q.1 q.2 * Dq m2 (subX r2 m2 q.1 q.2) -
        Complex.sinh (2 * D * (q.1 - q.2)) * Cq r2 (subX r2 m2 q.1 q.2)
    let d_f : ℂ × ℂ → ℂ := fun q =>
      2 * Complex.I * γ * subX r2 m2 q.1 q.2 * Cq r2 (subX r2 m2 q.1 q.2)
    have heq : ffCoreScaled Jp γ D h = fun q =>
      ((ap_f q + am_f q + 2 * Dq m2 (subX r2 m2 q.1 q.2)) / 4) • (1 : Bond) +
      ((ap_f q + am_f q - 2 * Dq m2 (subX r2 m2 q.1 q.2)) / 4) • PauliString.toOp ![Pauli.Z, Pauli.Z] +
      ((ap_f q - am_f q) / 4) • (Op.site Pauli.Z.matrix 0 + Op.site Pauli.Z.matrix 1) +
      ((cp_f q + cm_f q + 2 * d_f q) / 4) • PauliString.toOp ![Pauli.X, Pauli.X] +
      ((cp_f q + cm_f q - 2 * d_f q) / 4) • PauliString.toOp ![Pauli.Y, Pauli.Y] +
      ((cm_f q - cp_f q) / (4 * Complex.I)) •
        (PauliString.toOp ![Pauli.X, Pauli.Y] - PauliString.toOp ![Pauli.Y, Pauli.X]) :=
      funext fun q => ffGate_eq_pauli _ _ _ _ _ _
    rw [heq]
    have h1 := (((hap.add ham).add ((analyticAt_const (v := (2 : ℂ))).mul hDX)).div
      (analyticAt_const (v := (4 : ℂ))) (by norm_num)).smul (analyticAt_const (v := (1 : Bond)))
    have h2 := (((hap.add ham).sub ((analyticAt_const (v := (2 : ℂ))).mul hDX)).div
      (analyticAt_const (v := (4 : ℂ))) (by norm_num)).smul
      (analyticAt_const (v := PauliString.toOp ![Pauli.Z, Pauli.Z]))
    have h3 := ((hap.sub ham).div (analyticAt_const (v := (4 : ℂ))) (by norm_num)).smul
      (analyticAt_const (v := ((Op.site Pauli.Z.matrix (0 : Fin 2) +
        Op.site Pauli.Z.matrix 1) : Bond)))
    have h4 := (((hcp.add hcm).add ((analyticAt_const (v := (2 : ℂ))).mul hd)).div
      (analyticAt_const (v := (4 : ℂ))) (by norm_num)).smul
      (analyticAt_const (v := PauliString.toOp ![Pauli.X, Pauli.X]))
    have h5 := (((hcp.add hcm).sub ((analyticAt_const (v := (2 : ℂ))).mul hd)).div
      (analyticAt_const (v := (4 : ℂ))) (by norm_num)).smul
      (analyticAt_const (v := PauliString.toOp ![Pauli.Y, Pauli.Y]))
    have h6 := ((hcm.sub hcp).div (analyticAt_const (v := 4 * Complex.I))
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)).smul
      (analyticAt_const (v := PauliString.toOp ![Pauli.X, Pauli.Y] -
        PauliString.toOp ![Pauli.Y, Pauli.X]))
    exact ((((h1.add h2).add h3).add h4).add h5).add h6
  exact (hDX.inv (Complex.exp_ne_zero _)).smul hgate

private theorem hasDerivAt_addX_right {r2 m2 a b : ℂ}
    (haC : 1 - r2 * a ^ 2 ≠ 0) (haD : 1 + m2 * a ^ 2 ≠ 0)
    (hbC : 1 - r2 * b ^ 2 ∈ Complex.slitPlane) (hbD : 1 + m2 * b ^ 2 ∈ Complex.slitPlane)
    (hden : 1 + m2 * r2 * b ^ 2 * a ^ 2 ≠ 0)
    (hCq : Cq r2 (addX r2 m2 b a) =
      (Cq r2 b * Cq r2 a - r2 * b * a * Dq m2 b * Dq m2 a) / (1 + m2 * r2 * b ^ 2 * a ^ 2))
    (hDq : Dq m2 (addX r2 m2 b a) =
      (Dq m2 b * Dq m2 a + m2 * b * a * Cq r2 b * Cq r2 a) / (1 + m2 * r2 * b ^ 2 * a ^ 2)) :
    HasDerivAt (fun w => addX r2 m2 a w)
      (Cq r2 (addX r2 m2 a b) * Dq m2 (addX r2 m2 a b) / (Cq r2 b * Dq m2 b)) b := by
  have hd := hasDerivAt_addX_left hbC hbD haC haD hden hCq hDq
  have heq : (fun w => addX r2 m2 a w) = fun w => addX r2 m2 w a :=
    funext fun w => addX_comm r2 m2 a w
  rw [heq, addX_comm r2 m2 a b]
  exact hd

private theorem addX_subX {r2 m2 : ℂ} {δ₁ δ₂ : ℝ} (hle : δ₂ ≤ δ₁)
    (hgp : ∀ a ∈ Metric.ball (0 : ℂ) δ₁, ∀ b ∈ Metric.ball (0 : ℂ) δ₁,
      (1 - r2 * a ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * a ^ 2 ∈ Complex.slitPlane) ∧
      (1 - r2 * b ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * b ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * r2 * a ^ 2 * b ^ 2 ≠ 0) ∧
      (1 - r2 * addX r2 m2 a b ^ 2 ∈ Complex.slitPlane) ∧
      (1 + m2 * addX r2 m2 a b ^ 2 ∈ Complex.slitPlane) ∧
      0 < (Cq r2 (addX r2 m2 a b)).re ∧
      0 < (Dq m2 (addX r2 m2 a b)).re ∧
      0 < ((Cq r2 a * Cq r2 b - r2 * a * b * Dq m2 a * Dq m2 b) /
        (1 + m2 * r2 * a ^ 2 * b ^ 2)).re ∧
      0 < ((Dq m2 a * Dq m2 b + m2 * a * b * Cq r2 a * Cq r2 b) /
        (1 + m2 * r2 * a ^ 2 * b ^ 2)).re)
    (hmap : ∀ a ∈ Metric.ball (0 : ℂ) δ₂, ∀ b ∈ Metric.ball (0 : ℂ) δ₂,
      subX r2 m2 a b ∈ Metric.ball (0 : ℂ) δ₁)
    {u v w : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) δ₂) (hv : v ∈ Metric.ball (0 : ℂ) δ₂)
    (hw : w ∈ Metric.ball (0 : ℂ) δ₂) :
    addX r2 m2 (subX r2 m2 u v) (subX r2 m2 v w) = subX r2 m2 u w := by
  let F : ℂ → ℂ := fun t => addX r2 m2 (subX r2 m2 u t) (subX r2 m2 t w)
  have neg_ball {z : ℂ} {δ : ℝ} (hz : z ∈ Metric.ball (0 : ℂ) δ) :
      -z ∈ Metric.ball (0 : ℂ) δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hderiv (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) δ₂) : HasDerivAt F 0 t := by
    have ht1 : t ∈ Metric.ball (0 : ℂ) δ₁ := Metric.ball_subset_ball hle ht
    have hu1 : u ∈ Metric.ball (0 : ℂ) δ₁ := Metric.ball_subset_ball hle hu
    have hw1 : w ∈ Metric.ball (0 : ℂ) δ₁ := Metric.ball_subset_ball hle hw
    obtain ⟨htC_neg, htD_neg, huC, huD, hden_tu, htuC, htuD, hreCq_tu, hreDq_tu, hreCR_tu, hreDR_tu⟩ :=
      hgp (-t) (neg_ball ht1) u hu1
    obtain ⟨htC, htD, hwC_neg, hwD_neg, hden_tw, htwC, htwD, hreCq_tw, hreDq_tw, hreCR_tw, hreDR_tw⟩ :=
      hgp t ht1 (-w) (neg_ball hw1)
    set x₁ := subX r2 m2 u t
    set x₂ := subX r2 m2 t w
    have hx1 : x₁ ∈ Metric.ball (0 : ℂ) δ₁ := hmap u hu t ht
    have hx2 : x₂ ∈ Metric.ball (0 : ℂ) δ₁ := hmap t ht w hw
    obtain ⟨hx1C, hx1D, hx2C, hx2D, hden12, hx12C, hx12D, hreCq12, hreDq12, hreCR12, hreDR12⟩ :=
      hgp x₁ hx1 x₂ hx2
    obtain ⟨_, _, _, _, hden21, hx21C, hx21D, hreCq21, hreDq21, hreCR21, hreDR21⟩ :=
      hgp x₂ hx2 x₁ hx1
    have hCq_tu := Cq_addX_eq (Complex.slitPlane_ne_zero htC_neg) (Complex.slitPlane_ne_zero htD_neg)
      (Complex.slitPlane_ne_zero huC) (Complex.slitPlane_ne_zero huD)
      hden_tu (Complex.slitPlane_ne_zero htuC) hreCq_tu hreCR_tu
    have hDq_tu := Dq_addX_eq (Complex.slitPlane_ne_zero htC_neg) (Complex.slitPlane_ne_zero htD_neg)
      (Complex.slitPlane_ne_zero huC) (Complex.slitPlane_ne_zero huD)
      hden_tu (Complex.slitPlane_ne_zero htuD) hreDq_tu hreDR_tu
    have hCq_tw := Cq_addX_eq (Complex.slitPlane_ne_zero htC) (Complex.slitPlane_ne_zero htD)
      (Complex.slitPlane_ne_zero hwC_neg) (Complex.slitPlane_ne_zero hwD_neg)
      hden_tw (Complex.slitPlane_ne_zero htwC) hreCq_tw hreCR_tw
    have hDq_tw := Dq_addX_eq (Complex.slitPlane_ne_zero htC) (Complex.slitPlane_ne_zero htD)
      (Complex.slitPlane_ne_zero hwC_neg) (Complex.slitPlane_ne_zero hwD_neg)
      hden_tw (Complex.slitPlane_ne_zero htwD) hreDq_tw hreDR_tw
    have hCq12 := Cq_addX_eq (Complex.slitPlane_ne_zero hx1C) (Complex.slitPlane_ne_zero hx1D)
      (Complex.slitPlane_ne_zero hx2C) (Complex.slitPlane_ne_zero hx2D)
      hden12 (Complex.slitPlane_ne_zero hx12C) hreCq12 hreCR12
    have hDq12 := Dq_addX_eq (Complex.slitPlane_ne_zero hx1C) (Complex.slitPlane_ne_zero hx1D)
      (Complex.slitPlane_ne_zero hx2C) (Complex.slitPlane_ne_zero hx2D)
      hden12 (Complex.slitPlane_ne_zero hx12D) hreDq12 hreDR12
    have hCq21 := Cq_addX_eq (Complex.slitPlane_ne_zero hx2C) (Complex.slitPlane_ne_zero hx2D)
      (Complex.slitPlane_ne_zero hx1C) (Complex.slitPlane_ne_zero hx1D)
      hden21 (Complex.slitPlane_ne_zero hx21C) hreCq21 hreCR21
    have hDq21 := Dq_addX_eq (Complex.slitPlane_ne_zero hx2C) (Complex.slitPlane_ne_zero hx2D)
      (Complex.slitPlane_ne_zero hx1C) (Complex.slitPlane_ne_zero hx1D)
      hden21 (Complex.slitPlane_ne_zero hx21D) hreDq21 hreDR21
    set d1 := -(Cq r2 x₁ * Dq m2 x₁ / (Cq r2 t * Dq m2 t))
    set d2 := Cq r2 x₂ * Dq m2 x₂ / (Cq r2 t * Dq m2 t)
    have hd1 : HasDerivAt (fun s => subX r2 m2 u s) d1 t := by
      have hL := hasDerivAt_addX_left htC_neg htD_neg
        (Complex.slitPlane_ne_zero huC) (Complex.slitPlane_ne_zero huD)
        hden_tu hCq_tu hDq_tu
      have hc := hL.comp t (hasDerivAt_id t).neg
      convert hc using 1
      · funext s; simp only [Function.comp_apply, subX, addX_comm]
      · simp only [d1, x₁, subX, addX_comm r2 m2 (-t) u, Cq_neg, Dq_neg]; ring
    have hd2 : HasDerivAt (fun s => subX r2 m2 s w) d2 t :=
      hasDerivAt_addX_left htC htD
        (Complex.slitPlane_ne_zero hwC_neg) (Complex.slitPlane_ne_zero hwD_neg)
        hden_tw hCq_tw hDq_tw
    have hC1_d : HasDerivAt (fun s => Cq r2 (subX r2 m2 u s)) (-(r2 * x₁) / Cq r2 x₁ * d1) t := by
      convert (hasDerivAt_Cq hx1C).comp t hd1 using 1
      funext s; rfl
    have hD1_d : HasDerivAt (fun s => Dq m2 (subX r2 m2 u s)) (m2 * x₁ / Dq m2 x₁ * d1) t := by
      convert (hasDerivAt_Dq hx1D).comp t hd1 using 1
      funext s; rfl
    have hC2_d : HasDerivAt (fun s => Cq r2 (subX r2 m2 s w)) (-(r2 * x₂) / Cq r2 x₂ * d2) t := by
      convert (hasDerivAt_Cq hx2C).comp t hd2 using 1
      funext s; rfl
    have hD2_d : HasDerivAt (fun s => Dq m2 (subX r2 m2 s w)) (m2 * x₂ / Dq m2 x₂ * d2) t := by
      convert (hasDerivAt_Dq hx2D).comp t hd2 using 1
      funext s; rfl
    have hnum_d := (hd1.mul (hC2_d.mul hD2_d)).add (hd2.mul (hC1_d.mul hD1_d))
    have hden_d := (((hd1.pow 2).mul (hd2.pow 2)).const_mul (m2 * r2)).const_add 1
    have hF_d := hnum_d.div hden_d (by simpa [mul_assoc] using hden12)
    have hpx := hasDerivAt_addX_left hx1C hx1D
      (Complex.slitPlane_ne_zero hx2C) (Complex.slitPlane_ne_zero hx2D)
      hden12 hCq12 hDq12
    have hpy := hasDerivAt_addX_right (Complex.slitPlane_ne_zero hx1C)
      (Complex.slitPlane_ne_zero hx1D) hx2C hx2D hden21 hCq21 hDq21
    set px_v := ((1 * (Cq r2 x₂ * Dq m2 x₂) +
        x₂ * ((-(r2 * x₁) / Cq r2 x₁) * Dq m2 x₁ + Cq r2 x₁ * (m2 * x₁ / Dq m2 x₁))) *
          (1 + m2 * r2 * x₁ ^ 2 * x₂ ^ 2) -
        (x₁ * (Cq r2 x₂ * Dq m2 x₂) + x₂ * (Cq r2 x₁ * Dq m2 x₁)) *
          (2 * m2 * r2 * x₁ * x₂ ^ 2)) / (1 + m2 * r2 * x₁ ^ 2 * x₂ ^ 2) ^ 2
    set py_v := ((1 * (Cq r2 x₁ * Dq m2 x₁) +
        x₁ * ((-(r2 * x₂) / Cq r2 x₂) * Dq m2 x₂ + Cq r2 x₂ * (m2 * x₂ / Dq m2 x₂))) *
          (1 + m2 * r2 * x₁ ^ 2 * x₂ ^ 2) -
        (x₁ * (Cq r2 x₂ * Dq m2 x₂) + x₂ * (Cq r2 x₁ * Dq m2 x₁)) *
          (2 * m2 * r2 * x₁ ^ 2 * x₂)) / (1 + m2 * r2 * x₁ ^ 2 * x₂ ^ 2) ^ 2
    have hdx_eq : px_v =
        Cq r2 (addX r2 m2 x₁ x₂) * Dq m2 (addX r2 m2 x₁ x₂) / (Cq r2 x₁ * Dq m2 x₁) := by
      have h1d := ((hasDerivAt_id x₁).mul_const (Cq r2 x₂ * Dq m2 x₂)).add
        (((hasDerivAt_Cq hx1C).mul (hasDerivAt_Dq hx1D)).const_mul x₂)
      have h2d : HasDerivAt (fun s => 1 + m2 * r2 * s ^ 2 * x₂ ^ 2)
          (2 * m2 * r2 * x₁ * x₂ ^ 2) x₁ := by
        have hp := (((hasDerivAt_pow 2 x₁).const_mul (m2 * r2)).mul_const (x₂ ^ 2)).const_add 1
        exact hp.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have hd_l : HasDerivAt (fun s => addX r2 m2 s x₂) px_v x₁ :=
        ((h1d.div h2d hden12).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by unfold addX; dsimp; ring)).congr_deriv
          (by dsimp [px_v])
      exact hd_l.unique hpx
    have hdy_eq : py_v =
        Cq r2 (addX r2 m2 x₁ x₂) * Dq m2 (addX r2 m2 x₁ x₂) / (Cq r2 x₂ * Dq m2 x₂) := by
      have h1d := ((hasDerivAt_const x₂ x₁).mul
        ((hasDerivAt_Cq hx2C).mul (hasDerivAt_Dq hx2D))).add
        ((hasDerivAt_id x₂).mul_const (Cq r2 x₁ * Dq m2 x₁))
      have h2d : HasDerivAt (fun s => 1 + m2 * r2 * x₁ ^ 2 * s ^ 2)
          (2 * m2 * r2 * x₁ ^ 2 * x₂) x₂ := by
        have hp := ((hasDerivAt_pow 2 x₂).const_mul (m2 * r2 * x₁ ^ 2)).const_add 1
        exact hp.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have hd_r : HasDerivAt (fun s => addX r2 m2 x₁ s) py_v x₂ :=
        ((h1d.div h2d hden12).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by unfold addX; dsimp; ring)).congr_deriv
          (by dsimp [py_v]; ring)
      exact hd_r.unique hpy
    convert hF_d using 1
    · funext s; unfold F addX; dsimp; ring
    · have hCt : Cq r2 t ≠ 0 := Complex.exp_ne_zero _
      have hDt : Dq m2 t ≠ 0 := Complex.exp_ne_zero _
      have hC1 : Cq r2 x₁ ≠ 0 := Complex.exp_ne_zero _
      have hD1 : Dq m2 x₁ ≠ 0 := Complex.exp_ne_zero _
      have hC2 : Cq r2 x₂ ≠ 0 := Complex.exp_ne_zero _
      have hD2 : Dq m2 x₂ ≠ 0 := Complex.exp_ne_zero _
      have hden_ne : 1 + m2 * r2 * x₁ ^ 2 * x₂ ^ 2 ≠ 0 := hden12
      have hzero : px_v * d1 + py_v * d2 = 0 := by
        rw [hdx_eq, hdy_eq]; dsimp [d1, d2]; field_simp [hCt, hDt, hC1, hD1, hC2, hD2]; ring
      symm
      rw [← hzero]
      dsimp only [px_v, py_v, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      simp only [show subX r2 m2 u t = x₁ from rfl, show subX r2 m2 t w = x₂ from rfl]
      field_simp [hden_ne, hC1, hD1, hC2, hD2]
      ring
  have hconst : F v = F w :=
    (convex_ball (0 : ℂ) δ₂).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball ht]
        simpa using (hderiv t ht).hasFDerivAt.fderiv)
      hv hw
  simpa [F, subX_self, addX_zero_right] using hconst

private theorem ffBraid_braid (Jp γ D h : ℂ) {δ₁ δ₂ : ℝ} (hle : δ₂ ≤ δ₁)
    (hgp : ∀ a ∈ Metric.ball (0 : ℂ) δ₁, ∀ b ∈ Metric.ball (0 : ℂ) δ₁,
      (1 - (h ^ 2 - 4 * Jp ^ 2) * a ^ 2 ∈ Complex.slitPlane) ∧
      (1 + 4 * γ ^ 2 * a ^ 2 ∈ Complex.slitPlane) ∧
      (1 - (h ^ 2 - 4 * Jp ^ 2) * b ^ 2 ∈ Complex.slitPlane) ∧
      (1 + 4 * γ ^ 2 * b ^ 2 ∈ Complex.slitPlane) ∧
      (1 + 4 * γ ^ 2 * (h ^ 2 - 4 * Jp ^ 2) * a ^ 2 * b ^ 2 ≠ 0) ∧
      (1 - (h ^ 2 - 4 * Jp ^ 2) * addX (h ^ 2 - 4 * Jp ^ 2) (4 * γ ^ 2) a b ^ 2 ∈
        Complex.slitPlane) ∧
      (1 + 4 * γ ^ 2 * addX (h ^ 2 - 4 * Jp ^ 2) (4 * γ ^ 2) a b ^ 2 ∈
        Complex.slitPlane) ∧
      0 < (Cq (h ^ 2 - 4 * Jp ^ 2) (addX (h ^ 2 - 4 * Jp ^ 2) (4 * γ ^ 2) a b)).re ∧
      0 < (Dq (4 * γ ^ 2) (addX (h ^ 2 - 4 * Jp ^ 2) (4 * γ ^ 2) a b)).re ∧
      0 < ((Cq (h ^ 2 - 4 * Jp ^ 2) a * Cq (h ^ 2 - 4 * Jp ^ 2) b -
        (h ^ 2 - 4 * Jp ^ 2) * a * b * Dq (4 * γ ^ 2) a * Dq (4 * γ ^ 2) b) /
        (1 + 4 * γ ^ 2 * (h ^ 2 - 4 * Jp ^ 2) * a ^ 2 * b ^ 2)).re ∧
      0 < ((Dq (4 * γ ^ 2) a * Dq (4 * γ ^ 2) b +
        4 * γ ^ 2 * a * b * Cq (h ^ 2 - 4 * Jp ^ 2) a * Cq (h ^ 2 - 4 * Jp ^ 2) b) /
        (1 + 4 * γ ^ 2 * (h ^ 2 - 4 * Jp ^ 2) * a ^ 2 * b ^ 2)).re)
    (hmap : ∀ a ∈ Metric.ball (0 : ℂ) δ₂, ∀ b ∈ Metric.ball (0 : ℂ) δ₂,
      subX (h ^ 2 - 4 * Jp ^ 2) (4 * γ ^ 2) a b ∈ Metric.ball (0 : ℂ) δ₁)
    {u v w : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) δ₂) (hv : v ∈ Metric.ball (0 : ℂ) δ₂)
    (hw : w ∈ Metric.ball (0 : ℂ) δ₂) :
    Braid (ffBraid Jp γ D h) u v w := by
  set r2 := h ^ 2 - 4 * Jp ^ 2
  set m2 := 4 * γ ^ 2
  set X1 := subX r2 m2 u v
  set X2 := subX r2 m2 u w
  set X3 := subX r2 m2 v w
  have hx1 : X1 ∈ Metric.ball (0 : ℂ) δ₁ := hmap u hu v hv
  have hx3 : X3 ∈ Metric.ball (0 : ℂ) δ₁ := hmap v hv w hw
  obtain ⟨hx1C, hx1D, hx3C, hx3D, hden13, hx13C, hx13D, hreCq13, hreDq13, hreCR13, hreDR13⟩ :=
    hgp X1 hx1 X3 hx3
  have hadd : addX r2 m2 X1 X3 = X2 := addX_subX hle hgp hmap hu hv hw
  have hCq2 := Cq_addX_eq (Complex.slitPlane_ne_zero hx1C) (Complex.slitPlane_ne_zero hx1D)
    (Complex.slitPlane_ne_zero hx3C) (Complex.slitPlane_ne_zero hx3D)
    hden13 (Complex.slitPlane_ne_zero hx13C) hreCq13 hreCR13
  have hDq2 := Dq_addX_eq (Complex.slitPlane_ne_zero hx1C) (Complex.slitPlane_ne_zero hx1D)
    (Complex.slitPlane_ne_zero hx3C) (Complex.slitPlane_ne_zero hx3D)
    hden13 (Complex.slitPlane_ne_zero hx13D) hreDq13 hreDR13
  rw [hadd] at hCq2 hDq2
  set den := 1 + m2 * r2 * X1 ^ 2 * X3 ^ 2
  have hden_ne : den ≠ 0 := hden13
  set C1 := Cq r2 X1
  set D1 := Dq m2 X1
  set C3 := Cq r2 X3
  set D3 := Dq m2 X3
  set ch1 := Complex.cosh (2 * D * (u - v))
  set sh1 := Complex.sinh (2 * D * (u - v))
  set ch3 := Complex.cosh (2 * D * (v - w))
  set sh3 := Complex.sinh (2 * D * (v - w))
  set Ap1 := h * Complex.cosh (2 * D * (u + v)) + 2 * Jp * Complex.sinh (2 * D * (u + v))
  set Am1 := 2 * Jp * Complex.cosh (2 * D * (u + v)) + h * Complex.sinh (2 * D * (u + v))
  have hr2_eq : r2 = Ap1 ^ 2 - Am1 ^ 2 := by
    have hhyp := Complex.cosh_sq_sub_sinh_sq (2 * D * (u + v))
    dsimp [r2, Ap1, Am1]
    linear_combination -(h ^ 2 - 4 * Jp ^ 2) * hhyp
  have hch2 : Complex.cosh (2 * D * (u - w)) = ch1 * ch3 + sh1 * sh3 := by
    rw [show 2 * D * (u - w) = 2 * D * (u - v) + 2 * D * (v - w) by ring, Complex.cosh_add]
  have hsh2 : Complex.sinh (2 * D * (u - w)) = sh1 * ch3 + ch1 * sh3 := by
    rw [show 2 * D * (u - w) = 2 * D * (u - v) + 2 * D * (v - w) by ring, Complex.sinh_add]
  have hAp2 : h * Complex.cosh (2 * D * (u + w)) + 2 * Jp * Complex.sinh (2 * D * (u + w)) =
      Ap1 * ch3 - Am1 * sh3 := by
    rw [show 2 * D * (u + w) = 2 * D * (u + v) - 2 * D * (v - w) by ring,
      Complex.cosh_sub, Complex.sinh_sub]
    dsimp [Ap1, Am1, ch3, sh3]; ring
  have hAm2 : 2 * Jp * Complex.cosh (2 * D * (u + w)) + h * Complex.sinh (2 * D * (u + w)) =
      Am1 * ch3 - Ap1 * sh3 := by
    rw [show 2 * D * (u + w) = 2 * D * (u + v) - 2 * D * (v - w) by ring,
      Complex.cosh_sub, Complex.sinh_sub]
    dsimp [Ap1, Am1, ch3, sh3]; ring
  have hAp3 : h * Complex.cosh (2 * D * (v + w)) + 2 * Jp * Complex.sinh (2 * D * (v + w)) =
      (Ap1 * ch3 - Am1 * sh3) * ch1 - (Am1 * ch3 - Ap1 * sh3) * sh1 := by
    rw [← hAp2, ← hAm2, show 2 * D * (v + w) = 2 * D * (u + w) - 2 * D * (u - v) by ring,
      Complex.cosh_sub, Complex.sinh_sub]
    dsimp [ch1, sh1]; ring
  have hAm3 : 2 * Jp * Complex.cosh (2 * D * (v + w)) + h * Complex.sinh (2 * D * (v + w)) =
      (Am1 * ch3 - Ap1 * sh3) * ch1 - (Ap1 * ch3 - Am1 * sh3) * sh1 := by
    rw [← hAp2, ← hAm2, show 2 * D * (v + w) = 2 * D * (u + w) - 2 * D * (u - v) by ring,
      Complex.cosh_sub, Complex.sinh_sub]
    dsimp [ch1, sh1]; ring
  have hhom := ffGate_homog_braid X1 X3 C1 D1 C3 D3 ch1 sh1 ch3 sh3 Ap1 Am1 γ
    (by rw [← hr2_eq]; exact Cq_sq (Complex.slitPlane_ne_zero hx1C))
    (Dq_sq (Complex.slitPlane_ne_zero hx1D))
    (by rw [← hr2_eq]; exact Cq_sq (Complex.slitPlane_ne_zero hx3C))
    (Dq_sq (Complex.slitPlane_ne_zero hx3D))
    (by linear_combination Complex.cosh_sq_sub_sinh_sq (2 * D * (u - v)))
    (by linear_combination Complex.cosh_sq_sub_sinh_sq (2 * D * (v - w)))
  have hF2_eq : den ^ 2 • ffCoreScaled Jp γ D h (u, w) =
      ffGate
        ((ch1 * ch3 + sh1 * sh3) * (C1 * C3 - (Ap1 ^ 2 - Am1 ^ 2) * X1 * X3 * D1 * D3) * den +
          Complex.I * (Ap1 * ch3 - Am1 * sh3) * (X1 * C3 * D3 + X3 * C1 * D1) *
            (D1 * D3 + m2 * X1 * X3 * C1 * C3))
        ((ch1 * ch3 + sh1 * sh3) * (C1 * C3 - (Ap1 ^ 2 - Am1 ^ 2) * X1 * X3 * D1 * D3) * den -
          Complex.I * (Ap1 * ch3 - Am1 * sh3) * (X1 * C3 * D3 + X3 * C1 * D1) *
            (D1 * D3 + m2 * X1 * X3 * C1 * C3))
        ((D1 * D3 + m2 * X1 * X3 * C1 * C3) * den)
        (Complex.I * (Am1 * ch3 - Ap1 * sh3) * (X1 * C3 * D3 + X3 * C1 * D1) *
            (D1 * D3 + m2 * X1 * X3 * C1 * C3) +
          (sh1 * ch3 + ch1 * sh3) * (C1 * C3 - (Ap1 ^ 2 - Am1 ^ 2) * X1 * X3 * D1 * D3) * den)
        (Complex.I * (Am1 * ch3 - Ap1 * sh3) * (X1 * C3 * D3 + X3 * C1 * D1) *
            (D1 * D3 + m2 * X1 * X3 * C1 * C3) -
          (sh1 * ch3 + ch1 * sh3) * (C1 * C3 - (Ap1 ^ 2 - Am1 ^ 2) * X1 * X3 * D1 * D3) * den)
        (2 * Complex.I * γ * (X1 * C3 * D3 + X3 * C1 * D1) *
          (C1 * C3 - (Ap1 ^ 2 - Am1 ^ 2) * X1 * X3 * D1 * D3)) := by
    have hX2_eq : subX r2 m2 u w = (X1 * C3 * D3 + X3 * C1 * D1) / den := hadd.symm
    change den ^ 2 • ffGate _ _ _ _ _ _ = ffGate _ _ _ _ _ _
    simp only [show h ^ 2 - 4 * Jp ^ 2 = r2 from rfl, show 4 * γ ^ 2 = m2 from rfl]
    rw [hCq2, hDq2, hX2_eq, hch2, hsh2, hAp2, hAm2, ← hr2_eq]
    ext s t
    obtain ⟨i, j, rfl⟩ : ∃ i j, s = ![i, j] := ⟨s 0, s 1, funext fun r => by fin_cases r <;> rfl⟩
    obtain ⟨k, l, rfl⟩ : ∃ k l, t = ![k, l] := ⟨t 0, t 1, funext fun r => by fin_cases r <;> rfl⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [ffGate] <;> field_simp [hden_ne]
  have hF3_eq : ffCoreScaled Jp γ D h (v, w) =
      ffGate (ch3 * C3 + Complex.I * ((Ap1 * ch3 - Am1 * sh3) * ch1 - (Am1 * ch3 - Ap1 * sh3) * sh1) * X3 * D3)
        (ch3 * C3 - Complex.I * ((Ap1 * ch3 - Am1 * sh3) * ch1 - (Am1 * ch3 - Ap1 * sh3) * sh1) * X3 * D3) D3
        (Complex.I * ((Am1 * ch3 - Ap1 * sh3) * ch1 - (Ap1 * ch3 - Am1 * sh3) * sh1) * X3 * D3 + sh3 * C3)
        (Complex.I * ((Am1 * ch3 - Ap1 * sh3) * ch1 - (Ap1 * ch3 - Am1 * sh3) * sh1) * X3 * D3 - sh3 * C3)
        (2 * Complex.I * γ * X3 * C3) := by
    change ffGate _ _ _ _ _ _ = ffGate _ _ _ _ _ _
    rw [hAp3, hAm3]
  have hcore_br :
      rightBond (ffCoreScaled Jp γ D h (u, v)) *
        leftBond (ffCoreScaled Jp γ D h (u, w)) *
        rightBond (ffCoreScaled Jp γ D h (v, w)) =
      leftBond (ffCoreScaled Jp γ D h (v, w)) *
        rightBond (ffCoreScaled Jp γ D h (u, w)) *
        leftBond (ffCoreScaled Jp γ D h (u, v)) := by
    have hmul : den ^ 2 •
        (rightBond (ffCoreScaled Jp γ D h (u, v)) *
          leftBond (ffCoreScaled Jp γ D h (u, w)) *
          rightBond (ffCoreScaled Jp γ D h (v, w))) =
        den ^ 2 •
        (leftBond (ffCoreScaled Jp γ D h (v, w)) *
          rightBond (ffCoreScaled Jp γ D h (u, w)) *
          leftBond (ffCoreScaled Jp γ D h (u, v))) := by
      have hl : den ^ 2 •
          (rightBond (ffCoreScaled Jp γ D h (u, v)) *
            leftBond (ffCoreScaled Jp γ D h (u, w)) *
            rightBond (ffCoreScaled Jp γ D h (v, w))) =
          rightBond (ffCoreScaled Jp γ D h (u, v)) *
            leftBond (den ^ 2 • ffCoreScaled Jp γ D h (u, w)) *
            rightBond (ffCoreScaled Jp γ D h (v, w)) := by
        simp only [leftBond, Op.embed_smul, smul_mul_assoc, mul_smul_comm]
      have hr : den ^ 2 •
          (leftBond (ffCoreScaled Jp γ D h (v, w)) *
            rightBond (ffCoreScaled Jp γ D h (u, w)) *
            leftBond (ffCoreScaled Jp γ D h (u, v))) =
          leftBond (ffCoreScaled Jp γ D h (v, w)) *
            rightBond (den ^ 2 • ffCoreScaled Jp γ D h (u, w)) *
            leftBond (ffCoreScaled Jp γ D h (u, v)) := by
        simp only [rightBond, Op.embed_smul, smul_mul_assoc, mul_smul_comm]
      rw [hl, hr, hF2_eq, hF3_eq]
      dsimp only at hhom
      rw [show den = 1 + m2 * (Ap1 ^ 2 - Am1 ^ 2) * X1 ^ 2 * X3 ^ 2 by
        dsimp only [den]; rw [hr2_eq]]
      exact hhom
    exact smul_right_injective Triple (pow_ne_zero 2 hden_ne) hmul
  simp only [Braid, ffBraid, leftBond, rightBond, Op.embed_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  exact congrArg₂ (· • ·) (by ring) hcore_br

private theorem ffBraid_density (Jp γ D h τ : ℝ)
    (hC : 1 - ((h : ℂ) ^ 2 - 4 * (Jp : ℂ) ^ 2) * (τ : ℂ) ^ 2 ∈ Complex.slitPlane)
    (hD : 1 + 4 * (γ : ℂ) ^ 2 * (τ : ℂ) ^ 2 ∈ Complex.slitPlane)
    (hden0 : 1 + 4 * (γ : ℂ) ^ 2 * ((h : ℂ) ^ 2 - 4 * (Jp : ℂ) ^ 2) *
      (τ : ℂ) ^ 2 * (-(τ : ℂ)) ^ 2 ≠ 0) :
    let r2 : ℝ := h ^ 2 - 4 * Jp ^ 2
    let m2 : ℝ := 4 * γ ^ 2
    let sτ : ℝ := Real.sqrt ((1 - r2 * τ ^ 2) * (1 + m2 * τ ^ 2))
    let Apτ : ℝ := h * Real.cosh (4 * D * τ) + 2 * Jp * Real.sinh (4 * D * τ)
    let Amτ : ℝ := 2 * Jp * Real.cosh (4 * D * τ) + h * Real.sinh (4 * D * τ)
    density (ffBraid (Jp : ℂ) (γ : ℂ) (D : ℂ) (h : ℂ)) τ =
      ((Amτ / (2 * sτ) + γ / sτ : ℝ) : ℂ) • PauliString.toOp ![Pauli.X, Pauli.X] +
      ((Amτ / (2 * sτ) - γ / sτ : ℝ) : ℂ) • PauliString.toOp ![Pauli.Y, Pauli.Y] +
      (D : ℂ) • (PauliString.toOp ![Pauli.X, Pauli.Y] - PauliString.toOp ![Pauli.Y, Pauli.X]) +
      ((Apτ / (2 * sτ) : ℝ) : ℂ) • (Op.site Pauli.Z.matrix 0 + Op.site Pauli.Z.matrix 1) := by
  intro r2 m2 sτ Apτ Amτ
  set r2c : ℂ := (h : ℂ) ^ 2 - 4 * (Jp : ℂ) ^ 2
  set m2c : ℂ := 4 * (γ : ℂ) ^ 2
  have hr2_cast : r2c = (r2 : ℂ) := by push_cast [r2]; ring
  have hm2_cast : m2c = (m2 : ℂ) := by push_cast [m2]; ring
  have h1r : 0 < 1 - r2 * τ ^ 2 := by
    rw [hr2_cast] at hC
    have heq : 1 - (r2 : ℂ) * (τ : ℂ) ^ 2 = ((1 - r2 * τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq] at hC
    rcases Complex.mem_slitPlane_iff.mp hC with h1 | h2
    · exact Complex.ofReal_re (1 - r2 * τ ^ 2) ▸ h1
    · exfalso; exact h2 (Complex.ofReal_im (1 - r2 * τ ^ 2))
  have h1m : 0 < 1 + m2 * τ ^ 2 := by
    rw [hm2_cast] at hD
    have heq : 1 + (m2 : ℂ) * (τ : ℂ) ^ 2 = ((1 + m2 * τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq] at hD
    rcases Complex.mem_slitPlane_iff.mp hD with h1 | h2
    · exact Complex.ofReal_re (1 + m2 * τ ^ 2) ▸ h1
    · exfalso; exact h2 (Complex.ofReal_im (1 + m2 * τ ^ 2))
  have hCτ_eq : Cq r2c (τ : ℂ) = (Real.sqrt (1 - r2 * τ ^ 2) : ℂ) := by
    rw [Cq, hr2_cast]
    have : 1 - (r2 : ℂ) * (τ : ℂ) ^ 2 = ((1 - r2 * τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_log h1r.le,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1r]; ring_nf
  have hDτ_eq : Dq m2c (τ : ℂ) = (Real.sqrt (1 + m2 * τ ^ 2) : ℂ) := by
    rw [Dq, hm2_cast]
    have : 1 + (m2 : ℂ) * (τ : ℂ) ^ 2 = ((1 + m2 * τ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_log h1m.le,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1m]; ring_nf
  have hCDτ : Cq r2c (τ : ℂ) * Dq m2c (τ : ℂ) = (sτ : ℂ) := by
    rw [hCτ_eq, hDτ_eq, ← Complex.ofReal_mul, ← Real.sqrt_mul h1r.le]
  have hsτ_ne : (sτ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos h1r h1m)).ne'
  have hCq_self : Cq r2c (addX r2c m2c (τ : ℂ) (-(τ : ℂ))) =
      (Cq r2c (τ : ℂ) * Cq r2c (-(τ : ℂ)) -
        r2c * (τ : ℂ) * (-(τ : ℂ)) * Dq m2c (τ : ℂ) * Dq m2c (-(τ : ℂ))) /
        (1 + m2c * r2c * (τ : ℂ) ^ 2 * (-(τ : ℂ)) ^ 2) := by
    have h0 : addX r2c m2c (τ : ℂ) (-(τ : ℂ)) = 0 := subX_self r2c m2c (τ : ℂ)
    rw [h0, Cq_zero, Cq_neg, Dq_neg, eq_div_iff hden0]
    have h1 := Cq_sq (Complex.slitPlane_ne_zero hC)
    have h2 := Dq_sq (Complex.slitPlane_ne_zero hD)
    linear_combination -h1 - r2c * (τ : ℂ) ^ 2 * h2
  have hDq_self : Dq m2c (addX r2c m2c (τ : ℂ) (-(τ : ℂ))) =
      (Dq m2c (τ : ℂ) * Dq m2c (-(τ : ℂ)) +
        m2c * (τ : ℂ) * (-(τ : ℂ)) * Cq r2c (τ : ℂ) * Cq r2c (-(τ : ℂ))) /
        (1 + m2c * r2c * (τ : ℂ) ^ 2 * (-(τ : ℂ)) ^ 2) := by
    have h0 : addX r2c m2c (τ : ℂ) (-(τ : ℂ)) = 0 := subX_self r2c m2c (τ : ℂ)
    rw [h0, Dq_zero, Cq_neg, Dq_neg, eq_div_iff hden0]
    have h1 := Cq_sq (Complex.slitPlane_ne_zero hC)
    have h2 := Dq_sq (Complex.slitPlane_ne_zero hD)
    linear_combination -h2 + m2c * (τ : ℂ) ^ 2 * h1
  have hX_d : HasDerivAt (fun u : ℂ => subX r2c m2c u (τ : ℂ)) ((sτ : ℂ)⁻¹) (τ : ℂ) := by
    have hd := hasDerivAt_addX_left hC hD
      (by simpa using Complex.slitPlane_ne_zero hC)
      (by simpa using Complex.slitPlane_ne_zero hD) hden0 hCq_self hDq_self
    convert hd using 1
    · funext u; rfl
    · rw [show addX r2c m2c (τ : ℂ) (-(τ : ℂ)) = 0 from subX_self r2c m2c (τ : ℂ),
        Cq_zero, Dq_zero, mul_one, hCDτ, one_div]
  have hX0 : subX r2c m2c (τ : ℂ) (τ : ℂ) = 0 := subX_self r2c m2c (τ : ℂ)
  have hC_d : HasDerivAt (fun u : ℂ => Cq r2c (subX r2c m2c u (τ : ℂ))) 0 (τ : ℂ) := by
    have houter : HasDerivAt (Cq r2c) 0 (subX r2c m2c (τ : ℂ) (τ : ℂ)) := by
      rw [hX0]; simpa using hasDerivAt_Cq (r2 := r2c) (x := 0) (by simp [Complex.one_mem_slitPlane])
    have hc := HasDerivAt.comp (h := fun u : ℂ => subX r2c m2c u (τ : ℂ)) (τ : ℂ) houter hX_d
    simpa only [Function.comp_def, zero_mul] using hc
  have hD_d : HasDerivAt (fun u : ℂ => Dq m2c (subX r2c m2c u (τ : ℂ))) 0 (τ : ℂ) := by
    have houter : HasDerivAt (Dq m2c) 0 (subX r2c m2c (τ : ℂ) (τ : ℂ)) := by
      rw [hX0]; simpa using hasDerivAt_Dq (m2 := m2c) (x := 0) (by simp [Complex.one_mem_slitPlane])
    have hc := HasDerivAt.comp (h := fun u : ℂ => subX r2c m2c u (τ : ℂ)) (τ : ℂ) houter hX_d
    simpa only [Function.comp_def, zero_mul] using hc
  have hdm_d : HasDerivAt (fun u : ℂ => 2 * (D : ℂ) * (u - (τ : ℂ))) (2 * (D : ℂ)) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).sub_const (τ : ℂ)).const_mul (2 * (D : ℂ))
  have hdp_d : HasDerivAt (fun u : ℂ => 2 * (D : ℂ) * (u + (τ : ℂ))) (2 * (D : ℂ)) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).add_const (τ : ℂ)).const_mul (2 * (D : ℂ))
  have hch_d : HasDerivAt (fun u : ℂ => Complex.cosh (2 * (D : ℂ) * (u - (τ : ℂ)))) 0 (τ : ℂ) := by
    simpa using hdm_d.ccosh
  have hsh_d : HasDerivAt (fun u : ℂ => Complex.sinh (2 * (D : ℂ) * (u - (τ : ℂ))))
      (2 * (D : ℂ)) (τ : ℂ) := by
    simpa using hdm_d.csinh
  have hAp_d := (hdp_d.ccosh.const_mul (h : ℂ)).add (hdp_d.csinh.const_mul (2 * (Jp : ℂ)))
  have hAm_d := (hdp_d.ccosh.const_mul (2 * (Jp : ℂ))).add (hdp_d.csinh.const_mul (h : ℂ))
  have hAp_val : (h : ℂ) * Complex.cosh (2 * (D : ℂ) * ((τ : ℂ) + (τ : ℂ))) +
      2 * (Jp : ℂ) * Complex.sinh (2 * (D : ℂ) * ((τ : ℂ) + (τ : ℂ))) = (Apτ : ℂ) := by
    dsimp [Apτ]
    rw [show 2 * (D : ℂ) * ((τ : ℂ) + (τ : ℂ)) = ((4 * D * τ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  have hAm_val : 2 * (Jp : ℂ) * Complex.cosh (2 * (D : ℂ) * ((τ : ℂ) + (τ : ℂ))) +
      (h : ℂ) * Complex.sinh (2 * (D : ℂ) * ((τ : ℂ) + (τ : ℂ))) = (Amτ : ℂ) := by
    dsimp [Amτ]
    rw [show 2 * (D : ℂ) * ((τ : ℂ) + (τ : ℂ)) = ((4 * D * τ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  have htermAp : HasDerivAt (fun u : ℂ =>
      Complex.I * ((h : ℂ) * Complex.cosh (2 * (D : ℂ) * (u + (τ : ℂ))) +
        2 * (Jp : ℂ) * Complex.sinh (2 * (D : ℂ) * (u + (τ : ℂ)))) *
      subX r2c m2c u (τ : ℂ) * Dq m2c (subX r2c m2c u (τ : ℂ)))
      (Complex.I * (Apτ : ℂ) * (sτ : ℂ)⁻¹) (τ : ℂ) := by
    have hd := ((hAp_d.const_mul Complex.I).mul hX_d).mul hD_d
    convert hd using 1
    simp only [Pi.add_apply, Pi.mul_apply, hX0, Dq_zero, hAp_val]
    ring
  have htermAm : HasDerivAt (fun u : ℂ =>
      Complex.I * (2 * (Jp : ℂ) * Complex.cosh (2 * (D : ℂ) * (u + (τ : ℂ))) +
        (h : ℂ) * Complex.sinh (2 * (D : ℂ) * (u + (τ : ℂ)))) *
      subX r2c m2c u (τ : ℂ) * Dq m2c (subX r2c m2c u (τ : ℂ)))
      (Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹) (τ : ℂ) := by
    have hd := ((hAm_d.const_mul Complex.I).mul hX_d).mul hD_d
    convert hd using 1
    simp only [Pi.add_apply, Pi.mul_apply, hX0, Dq_zero, hAm_val]
    ring
  have hap_d := (hch_d.mul hC_d).add htermAp
  have ham_d := (hch_d.mul hC_d).sub htermAp
  have hcp_d := htermAm.add (hsh_d.mul hC_d)
  have hcm_d := htermAm.sub (hsh_d.mul hC_d)
  have hd_d := (hX_d.const_mul (2 * Complex.I * (γ : ℂ))).mul hC_d
  have hcore_d : HasDerivAt (fun u : ℂ => ffCoreScaled (Jp : ℂ) (γ : ℂ) (D : ℂ) (h : ℂ) (u, (τ : ℂ)))
      (((Complex.I * (Apτ : ℂ) * (sτ : ℂ)⁻¹ - (-Complex.I * (Apτ : ℂ) * (sτ : ℂ)⁻¹)) / 4) •
          ((Op.site Pauli.Z.matrix (0 : Fin 2) + Op.site Pauli.Z.matrix 1) : Bond) +
        (((Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ + 2 * (D : ℂ)) +
          (Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ - 2 * (D : ℂ)) +
          2 * (2 * Complex.I * (γ : ℂ) * (sτ : ℂ)⁻¹)) / 4) • PauliString.toOp ![Pauli.X, Pauli.X] +
        (((Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ + 2 * (D : ℂ)) +
          (Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ - 2 * (D : ℂ)) -
          2 * (2 * Complex.I * (γ : ℂ) * (sτ : ℂ)⁻¹)) / 4) • PauliString.toOp ![Pauli.Y, Pauli.Y] +
        (((Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ - 2 * (D : ℂ)) -
          (Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ + 2 * (D : ℂ))) / (4 * Complex.I)) •
          (PauliString.toOp ![Pauli.X, Pauli.Y] - PauliString.toOp ![Pauli.Y, Pauli.X])) (τ : ℂ) := by
    have h1 := ((((hap_d.add ham_d).add (hD_d.const_mul 2)).div_const 4).smul_const (1 : Bond))
    have h2 := ((((hap_d.add ham_d).sub (hD_d.const_mul 2)).div_const 4).smul_const
      (PauliString.toOp ![Pauli.Z, Pauli.Z]))
    have h3 := (((hap_d.sub ham_d).div_const 4).smul_const
      ((Op.site Pauli.Z.matrix (0 : Fin 2) + Op.site Pauli.Z.matrix 1) : Bond))
    have h4 := ((((hcp_d.add hcm_d).add (hd_d.const_mul 2)).div_const 4).smul_const
      (PauliString.toOp ![Pauli.X, Pauli.X]))
    have h5 := ((((hcp_d.add hcm_d).sub (hd_d.const_mul 2)).div_const 4).smul_const
      (PauliString.toOp ![Pauli.Y, Pauli.Y]))
    have h6 := (((hcm_d.sub hcp_d).div_const (4 * Complex.I)).smul_const
      (PauliString.toOp ![Pauli.X, Pauli.Y] - PauliString.toOp ![Pauli.Y, Pauli.X]))
    have hsum := ((((h1.add h2).add h3).add h4).add h5).add h6
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · exact ffGate_eq_pauli _ _ _ _ _ _
    · simp only [hX0, Cq_zero, sub_self, mul_zero, Complex.cosh_zero, Complex.sinh_zero,
        mul_one, add_zero, sub_zero, zero_add]
      norm_num
  have hinv_d : HasDerivAt (fun u : ℂ => (Dq m2c (subX r2c m2c u (τ : ℂ)))⁻¹) 0 (τ : ℂ) := by
    convert hD_d.inv (by rw [hX0, Dq_zero]; exact one_ne_zero) using 1
    rw [hX0, Dq_zero]; norm_num
  have hfull := hinv_d.smul hcore_d
  unfold density ffBraid
  erw [hfull.deriv]
  rw [hX0, Dq_zero, inv_one, one_smul, zero_smul, add_zero]
  simp only [smul_add, smul_smul]
  have hZ : (-Complex.I) * ((Complex.I * (Apτ : ℂ) * (sτ : ℂ)⁻¹ -
      -Complex.I * (Apτ : ℂ) * (sτ : ℂ)⁻¹) / 4) = ((Apτ / (2 * sτ) : ℝ) : ℂ) := by
    push_cast; field_simp [hsτ_ne]; rw [Complex.I_sq]; ring
  have hX : (-Complex.I) * (((Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ + 2 * (D : ℂ)) +
      (Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ - 2 * (D : ℂ)) +
      2 * (2 * Complex.I * (γ : ℂ) * (sτ : ℂ)⁻¹)) / 4) =
      ((Amτ / (2 * sτ) + γ / sτ : ℝ) : ℂ) := by
    push_cast; field_simp [hsτ_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hY : (-Complex.I) * (((Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ + 2 * (D : ℂ)) +
      (Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ - 2 * (D : ℂ)) -
      2 * (2 * Complex.I * (γ : ℂ) * (sτ : ℂ)⁻¹)) / 4) =
      ((Amτ / (2 * sτ) - γ / sτ : ℝ) : ℂ) := by
    push_cast; field_simp [hsτ_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hD' : (-Complex.I) * (((Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ - 2 * (D : ℂ)) -
      (Complex.I * (Amτ : ℂ) * (sτ : ℂ)⁻¹ + 2 * (D : ℂ))) / (4 * Complex.I)) = (D : ℂ) := by
    field_simp [Complex.I_ne_zero]; ring
  rw [hZ, hX, hY, hD']
  abel

private theorem isHermitian_real_smul {r : ℝ} {A : Bond} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
  simp

private theorem planar_density_isHermitian (Jp γ D h τ : ℝ)
    (hC : 1 - ((h : ℂ) ^ 2 - 4 * (Jp : ℂ) ^ 2) * (τ : ℂ) ^ 2 ∈ Complex.slitPlane)
    (hD : 1 + 4 * (γ : ℂ) ^ 2 * (τ : ℂ) ^ 2 ∈ Complex.slitPlane)
    (hden0 : 1 + 4 * (γ : ℂ) ^ 2 * ((h : ℂ) ^ 2 - 4 * (Jp : ℂ) ^ 2) *
      (τ : ℂ) ^ 2 * (-(τ : ℂ)) ^ 2 ≠ 0) :
    (density (ffBraid (Jp : ℂ) (γ : ℂ) (D : ℂ) (h : ℂ)) τ).IsHermitian := by
  rw [ffBraid_density Jp γ D h τ hC hD hden0]
  have hXX : (PauliString.toOp ![Pauli.X, Pauli.X]).IsHermitian := PauliString.toOp_isHermitian _
  have hYY : (PauliString.toOp ![Pauli.Y, Pauli.Y]).IsHermitian := PauliString.toOp_isHermitian _
  have hXY : (PauliString.toOp ![Pauli.X, Pauli.Y]).IsHermitian := PauliString.toOp_isHermitian _
  have hYX : (PauliString.toOp ![Pauli.Y, Pauli.X]).IsHermitian := PauliString.toOp_isHermitian _
  have hsite (i : Fin 2) : (Op.site Pauli.Z.matrix i).IsHermitian := by
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1; funext k; by_cases hk : k = i <;> simp [hk, (Pauli.matrix_isHermitian .Z).eq]
  exact (((isHermitian_real_smul hXX).add (isHermitian_real_smul hYY)).add
    (isHermitian_real_smul (hXY.sub hYX))).add (isHermitian_real_smul ((hsite 0).add (hsite 1)))

theorem periodicPlanarCanon_satisfies (Jp γ D h : ℝ) (hne : Jp ≠ 0 ∨ γ ≠ 0 ∨ D ≠ 0) :
    RegularTwoParameterRMatrix.Satisfies
      (SpinHalfNearestNeighbor.periodic.family (planarCanon Jp γ D h)) := by
  let r2 : ℂ := (h : ℂ) ^ 2 - 4 * (Jp : ℂ) ^ 2
  let m2 : ℂ := 4 * (γ : ℂ) ^ 2
  obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hle, hgp, hmap⟩ := goodFF_pair_def_and_radii r2 m2
  let C := ffBraid (Jp : ℂ) (γ : ℂ) (D : ℂ) (h : ℂ)
  have hdens0 : density C 0 = planarCanonBond Jp γ D h := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) δ₁ := Metric.mem_ball_self hδ₁
    have hgp0 := hgp 0 h0 0 h0
    have hd := ffBraid_density Jp γ D h 0 hgp0.1 hgp0.2.1 (by simp)
    rw [planarCanonBond_eq_pauli]
    convert hd using 1
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, mul_one,
      Real.sqrt_one, Real.cosh_zero, Real.sinh_zero]
    have c1 : ((Jp + γ : ℝ) : ℂ) = ((2 * Jp / 2 + γ / 1 : ℝ) : ℂ) := by push_cast; ring
    have c2 : ((Jp - γ : ℝ) : ℂ) = ((2 * Jp / 2 - γ / 1 : ℝ) : ℂ) := by push_cast; ring
    rw [c1, c2]
  refine ⟨δ₂, hδ₂, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨u, v⟩ ⟨hu, hv⟩
    have hgp_uv := hgp u (Metric.ball_subset_ball hle hu) (-v)
      (by simpa [Metric.mem_ball, dist_zero_right] using Metric.ball_subset_ball hle hv)
    exact ffBraid_analytic _ _ _ _ hgp_uv.1 hgp_uv.2.1
      (by simpa using hgp_uv.2.2.1) (by simpa using hgp_uv.2.2.2.1)
      (by simpa using hgp_uv.2.2.2.2.1) hgp_uv.2.2.2.2.2.1 hgp_uv.2.2.2.2.2.2.1
  · intro z _
    exact ffBraid_regular _ _ _ _ z
  · intro u hu v hv w hw
    exact ffBraid_braid _ _ _ _ hle hgp hmap hu hv hw
  · intro τ hτ
    have hτb : (τ : ℂ) ∈ Metric.ball (0 : ℂ) δ₁ :=
      Metric.ball_subset_ball hle (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hτ)
    have hgpτ := hgp (τ : ℂ) hτb (-(τ : ℂ)) (by simpa [Metric.mem_ball, dist_zero_right] using hτb)
    exact planar_density_isHermitian Jp γ D h τ hgpτ.1 hgpτ.2.1 hgpτ.2.2.2.2.1
  · erw [hdens0]
    exact planarCanonBond_isBondDensity Jp γ D h
  · change GeneralizedReshetikhinCondition.strictPart (density C 0) ≠ 0
    erw [hdens0]
    exact strictPart_planarCanonBond_ne_zero hne

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.FreeFermion8vB
