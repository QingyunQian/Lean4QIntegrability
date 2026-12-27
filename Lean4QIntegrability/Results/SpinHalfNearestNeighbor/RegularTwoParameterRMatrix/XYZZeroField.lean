module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Periodic.XyzZeroField
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.ZeroCorrection
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.EightVertex
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.RealFrame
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local analytic eight-vertex R-matrix for the periodic zero-field XYZ chain.

In oriented principal axes where `J = diag(x, y, t)` with `x, y, t, x + y ≠ 0` and `b = 0`,
set `α = x + y`, `g = (x - y) / α`, and `z = 2 * t / α`. Near `(A, b) = (1, 0)` the
polynomial curve `OnCurve g z A b` admits an explicit analytic parametrization via the
principal square root
`S(b) = exp ((1 / 2) * log (1 + (z^2 - 1 - g^2) * b^2 + g^2 * b^4))`
and `A(b) = (z * b + S(b)) / (1 - g^2 * b^2)`, avoiding elliptic functions and theta series.

The curve difference coordinate
`bd(b₁, b₂) = (b₁ * A(b₂) - A(b₁) * b₂) / (1 - g^2 * A(b₁) * b₁ * A(b₂) * b₂)`
satisfies transitivity `(b₁ ⊖ b₃) ⊖ (b₂ ⊖ b₃) = b₁ ⊖ b₂` by vanishing derivative along `b₃`,
matches the auxiliary intertwiner of `EightVertex.local_exchange`, and yields the braid
Yang–Baxter equation on a small polydisk around `(0, 0)`. Scaling by `2 / (A(bd) + 1)`
gives a Hermitian bond density along the real diagonal equal to `S(i α τ)⁻¹ • bondDensity`
and matching `bondDensity` at `τ = 0`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition
  (leftBond rightBond leftBond_apply rightBond_apply IsBondDensity)
open LocalConservedQuantityHierarchy.XYZZeroField
open NoHigherLocalCharges.IsingMixed
  (spin conj conj_one conj_add conj_smul conj_mul conj_sum conj_embed conj_tensor)
open NoHigherLocalCharges.SpinFrame (coordinates axes_and_bond_in_frame)
open NotApplicable (strictPart_eq_bondDensity)
open ReshetikhinFamily (fieldBondDensity fieldBondDensity_isBondDensity axisMatrix_isHermitian)
open scoped Matrix.Norms.Operator

noncomputable section

namespace XYZZeroField

private abbrev Bond := Op (Fin 2) (Fin 2)
private abbrev Triple := Op (Fin 2) (Fin 3)

/-! ### Local analytic parametrization of the zero-field eight-vertex curve -/

private def baxterRad (g z b : ℂ) : ℂ :=
  1 + (z ^ 2 - 1 - g ^ 2) * b ^ 2 + g ^ 2 * b ^ 4

private def baxterS (g z b : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (baxterRad g z b))

private def baxterA (g z b : ℂ) : ℂ :=
  (z * b + baxterS g z b) / (1 - g ^ 2 * b ^ 2)

private theorem baxterRad_zero (g z : ℂ) : baxterRad g z 0 = 1 := by
  simp [baxterRad]

private theorem baxterRad_neg (g z b : ℂ) : baxterRad g z (-b) = baxterRad g z b := by
  unfold baxterRad
  ring

private theorem baxterS_zero (g z : ℂ) : baxterS g z 0 = 1 := by
  simp [baxterS, baxterRad_zero]

private theorem baxterS_neg (g z b : ℂ) : baxterS g z (-b) = baxterS g z b := by
  simp [baxterS, baxterRad_neg]

private theorem baxterA_zero (g z : ℂ) : baxterA g z 0 = 1 := by
  simp [baxterA, baxterS_zero]

private theorem baxterS_sq {g z b : ℂ} (hrad : baxterRad g z b ≠ 0) :
    baxterS g z b ^ 2 = baxterRad g z b := by
  rw [baxterS, ← Complex.exp_nat_mul]
  have h : (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (baxterRad g z b)) =
      Complex.log (baxterRad g z b) := by norm_num; ring
  rw [h, Complex.exp_log hrad]

private theorem baxterS_eq_linear {g z b : ℂ} (hden : 1 - g ^ 2 * b ^ 2 ≠ 0) :
    baxterS g z b = baxterA g z b * (1 - g ^ 2 * b ^ 2) - z * b := by
  have hA : baxterA g z b * (1 - g ^ 2 * b ^ 2) = z * b + baxterS g z b :=
    div_mul_cancel₀ _ hden
  linear_combination -hA

private theorem baxter_onCurve {g z b : ℂ} (hrad : baxterRad g z b ≠ 0)
    (hden : 1 - g ^ 2 * b ^ 2 ≠ 0) :
    OnCurve g z (baxterA g z b) b := by
  have hS := baxterS_sq hrad
  rw [baxterS_eq_linear hden] at hS
  unfold OnCurve
  apply mul_right_cancel₀ hden
  dsimp [baxterRad] at hS
  linear_combination hS

private theorem analyticAt_baxterRad (g z b : ℂ) : AnalyticAt ℂ (baxterRad g z) b := by
  unfold baxterRad
  exact (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))).add
    (analyticAt_const.mul (analyticAt_id.pow 4))

private theorem hasDerivAt_baxterS {g z b : ℂ} (hslit : baxterRad g z b ∈ Complex.slitPlane) :
    HasDerivAt (baxterS g z)
      (((z ^ 2 - 1 - g ^ 2) * b + 2 * g ^ 2 * b ^ 3) / baxterS g z b) b := by
  have hrad_ne : baxterRad g z b ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hrad_d : HasDerivAt (baxterRad g z)
      (2 * (z ^ 2 - 1 - g ^ 2) * b + 4 * g ^ 2 * b ^ 3) b := by
    have h1 := ((hasDerivAt_pow 2 b).const_mul (z ^ 2 - 1 - g ^ 2)).const_add 1
    have h2 := (hasDerivAt_pow 4 b).const_mul (g ^ 2)
    convert h1.add h2 using 1
    · funext w; rfl
    · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hlog : HasDerivAt (fun w => (1 / 2 : ℂ) * Complex.log (baxterRad g z w))
      ((1 / 2 : ℂ) * ((2 * (z ^ 2 - 1 - g ^ 2) * b + 4 * g ^ 2 * b ^ 3) /
        baxterRad g z b)) b :=
    (hrad_d.clog hslit).const_mul (1 / 2 : ℂ)
  have hexp := hlog.cexp
  convert hexp using 1
  · funext w; rfl
  · have hS_ne : baxterS g z b ≠ 0 := Complex.exp_ne_zero _
    have hSsq : baxterS g z b ^ 2 = baxterRad g z b := baxterS_sq hrad_ne
    have : Complex.exp ((1 / 2 : ℂ) * Complex.log (baxterRad g z b)) = baxterS g z b := rfl
    rw [this, ← hSsq]
    field_simp [hS_ne]
    ring

private theorem analyticAt_baxterS {g z b : ℂ} (hslit : baxterRad g z b ∈ Complex.slitPlane) :
    AnalyticAt ℂ (baxterS g z) b := by
  have hopen : IsOpen {w : ℂ | baxterRad g z w ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by
      unfold baxterRad
      exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add
        (continuous_const.mul (continuous_id.pow 4)))
  have hdiff : DifferentiableOn ℂ (baxterS g z) {w : ℂ | baxterRad g z w ∈ Complex.slitPlane} :=
    fun w hw => (hasDerivAt_baxterS hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hslit)

private theorem analyticAt_baxterA {g z b : ℂ} (hslit : baxterRad g z b ∈ Complex.slitPlane)
    (hden : 1 - g ^ 2 * b ^ 2 ≠ 0) :
    AnalyticAt ℂ (baxterA g z) b := by
  unfold baxterA
  have hnum : AnalyticAt ℂ (fun w => z * w + baxterS g z w) b :=
    (analyticAt_const.mul analyticAt_id).add (analyticAt_baxterS hslit)
  have hdenA : AnalyticAt ℂ (fun w => 1 - g ^ 2 * w ^ 2) b :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2))
  exact hnum.div hdenA hden

private theorem hasDerivAt_baxterA {g z b : ℂ} (hslit : baxterRad g z b ∈ Complex.slitPlane)
    (hden : 1 - g ^ 2 * b ^ 2 ≠ 0) :
    HasDerivAt (baxterA g z)
      ((z * baxterA g z b - b + g ^ 2 * baxterA g z b ^ 2 * b) / baxterS g z b) b := by
  have hS_ne : baxterS g z b ≠ 0 := Complex.exp_ne_zero _
  have hrad_ne : baxterRad g z b ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hnum_d : HasDerivAt (fun w => z * w + baxterS g z w)
      (z + ((z ^ 2 - 1 - g ^ 2) * b + 2 * g ^ 2 * b ^ 3) / baxterS g z b) b := by
    convert ((hasDerivAt_id b).const_mul z).add (hasDerivAt_baxterS hslit) using 1
    · funext w; rfl
    · ring
  have hden_d : HasDerivAt (fun w => 1 - g ^ 2 * w ^ 2) (-(2 * g ^ 2 * b)) b := by
    convert HasDerivAt.const_sub 1 ((hasDerivAt_pow 2 b).const_mul (g ^ 2)) using 1
    norm_num; ring
  have hd := hnum_d.div hden_d hden
  convert hd using 1
  · funext w; rfl
  · have hS := baxterS_eq_linear (g := g) (z := z) hden
    have hcurve := baxter_onCurve hrad_ne hden
    unfold OnCurve at hcurve
    have hden2 : (1 - g ^ 2 * b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have hnum_eq : z + ((z ^ 2 - 1 - g ^ 2) * b + 2 * g ^ 2 * b ^ 3) / baxterS g z b =
        (z * baxterS g z b + (z ^ 2 - 1 - g ^ 2) * b + 2 * g ^ 2 * b ^ 3) / baxterS g z b := by
      field_simp [hS_ne]; ring
    rw [hnum_eq, div_eq_div_iff hS_ne hden2]
    have hden_cancel : ((z * baxterS g z b + (z ^ 2 - 1 - g ^ 2) * b + 2 * g ^ 2 * b ^ 3) /
        baxterS g z b * (1 - g ^ 2 * b ^ 2) - (z * b + baxterS g z b) * -(2 * g ^ 2 * b)) *
        baxterS g z b =
        (z * baxterS g z b + (z ^ 2 - 1 - g ^ 2) * b + 2 * g ^ 2 * b ^ 3) * (1 - g ^ 2 * b ^ 2) +
          (z * b + baxterS g z b) * (2 * g ^ 2 * b) * baxterS g z b := by
      field_simp [hS_ne]; ring
    rw [hden_cancel, hS]
    linear_combination (-g ^ 2 * b * (1 - g ^ 2 * b ^ 2)) * hcurve

/-! ### Difference coordinate and intertwiner identification -/

private def intU (A B a b : ℂ) : ℂ := B * a - A * b
private def intT (g A B a b : ℂ) : ℂ := 1 - g ^ 2 * A * B * a * b
private def intV (g A B a b : ℂ) : ℂ := g * (A * B - a * b)
private def intS (A B a b : ℂ) : ℂ := A * a - B * b
private def intL (g A B a b : ℂ) : ℂ := a * intS A B a b + A * a * b * g * intV g A B a b
private def intR (g A B a b : ℂ) : ℂ := A * intT g A B a b + b * intU A B a b

private def baxterBdiff (g z b₁ b₂ : ℂ) : ℂ :=
  intU (baxterA g z b₁) b₁ (baxterA g z b₂) b₂ /
    intT g (baxterA g z b₁) b₁ (baxterA g z b₂) b₂

private theorem baxterBdiff_self (g z b : ℂ) : baxterBdiff g z b b = 0 := by
  rw [baxterBdiff, intU, show b * baxterA g z b - baxterA g z b * b = 0 by ring, zero_div]

private theorem baxterBdiff_zero_right (g z b : ℂ) : baxterBdiff g z b 0 = b := by
  simp [baxterBdiff, intU, intT, baxterA_zero]

private theorem baxterBdiff_swap (g z b₁ b₂ : ℂ) :
    baxterBdiff g z b₁ b₂ = -baxterBdiff g z b₂ b₁ := by
  unfold baxterBdiff intU intT
  rw [← neg_div]
  congr 1 <;> ring

private theorem int_pairFlip {g z A B a b : ℂ} (h1 : OnCurve g z A B) (h2 : OnCurve g z a b) :
    intV g A B a b * intT g A B a b = g * intS A B a b * intU A B a b := by
  dsimp [OnCurve] at h1 h2
  dsimp [intV, intT, intS, intU]
  linear_combination g * a * b * h1 - g * A * B * h2

private theorem int_lt_factor {g z A B a b : ℂ} (h1 : OnCurve g z A B) (h2 : OnCurve g z a b) :
    intL g A B a b * intT g A B a b = intS A B a b * (a * (1 - g ^ 2 * A ^ 2 * b ^ 2)) := by
  have hp := int_pairFlip h1 h2
  dsimp [intL, intT, intU] at hp ⊢
  linear_combination g * A * a * b * hp

private theorem int_onCurve_simp {g z A B a b : ℂ} (h1 : OnCurve g z A B) (h2 : OnCurve g z a b)
    (ht : intT g A B a b ≠ 0) (ha : a ≠ 0) (hdA : 1 - g ^ 2 * A ^ 2 * b ^ 2 ≠ 0) :
    OnCurve g z (intR g A B a b / (a * (1 - g ^ 2 * A ^ 2 * b ^ 2)))
      (intU A B a b / intT g A B a b) := by
  have hd : a * (1 - g ^ 2 * A ^ 2 * b ^ 2) ≠ 0 := mul_ne_zero ha hdA
  unfold OnCurve
  field_simp [ht, hd]
  dsimp [OnCurve] at h1 h2
  dsimp [intR, intT, intU]
  let tot1 : ℂ :=
    a ^ 2 - B ^ 2 * a ^ 4 * b ^ 2 * g ^ 2 - 2 * A * B * a ^ 3 * b * g ^ 2 +
      2 * A * B * a ^ 3 * b ^ 3 * g ^ 2 - A ^ 2 * a ^ 2 * b ^ 2 * g ^ 2 -
      A ^ 2 * a ^ 2 * b ^ 4 * g ^ 2 + A ^ 2 * B ^ 2 * a ^ 4 * b ^ 2 * g ^ 4 +
      A ^ 2 * B ^ 2 * a ^ 4 * b ^ 4 * g ^ 4 + 2 * A ^ 3 * B * a ^ 3 * b ^ 3 * g ^ 4 -
      2 * A ^ 3 * B * a ^ 3 * b ^ 5 * g ^ 4 + A ^ 4 * a ^ 2 * b ^ 6 * g ^ 4 -
      A ^ 4 * B ^ 2 * a ^ 4 * b ^ 4 * g ^ 6
  let tot2 : ℂ :=
    B ^ 2 * a ^ 2 - 2 * A * B * a * b - A ^ 2 + A ^ 2 * b ^ 2 -
      A ^ 2 * B ^ 2 * a ^ 2 * b ^ 2 * g ^ 2 + 2 * A ^ 3 * B * a * b * g ^ 2 +
      2 * A ^ 3 * B * a * b ^ 3 * g ^ 2 + A ^ 4 * b ^ 2 * g ^ 2 - A ^ 4 * b ^ 4 * g ^ 2 -
      A ^ 4 * B ^ 2 * a ^ 2 * b ^ 2 * g ^ 4 - 2 * A ^ 5 * B * a * b ^ 3 * g ^ 4 +
      A ^ 6 * B ^ 2 * a ^ 2 * b ^ 4 * g ^ 6
  linear_combination tot1 * h1 + tot2 * h2

private theorem eq_of_sq_eq_of_re_pos {x y : ℂ} (hsq : x ^ 2 = y ^ 2)
    (hx : 0 < x.re) (hy : 0 < y.re) : x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have : x.re = -y.re := congrArg Complex.re h
    linarith

private theorem int_eq_smul_baxterBraid {g z A B a b : ℂ}
    (h1 : OnCurve g z A B) (h2 : OnCurve g z a b)
    (ht : intT g A B a b ≠ 0) (ha : a ≠ 0) (hdA : 1 - g ^ 2 * A ^ 2 * b ^ 2 ≠ 0)
    (hden : 1 - g ^ 2 * (intU A B a b / intT g A B a b) ^ 2 ≠ 0)
    (hrad : baxterRad g z (intU A B a b / intT g A B a b) ≠ 0)
    (hre_lhs : 0 < ((intR g A B a b / (a * (1 - g ^ 2 * A ^ 2 * b ^ 2))) *
      (1 - g ^ 2 * (intU A B a b / intT g A B a b) ^ 2) -
      z * (intU A B a b / intT g A B a b)).re)
    (hre_s : 0 < (baxterS g z (intU A B a b / intT g A B a b)).re) :
    let bd := intU A B a b / intT g A B a b
    intR g A B a b / (a * (1 - g ^ 2 * A ^ 2 * b ^ 2)) = baxterA g z bd ∧
      (intertwiner g A B a b).matrix =
        (intL g A B a b * intT g A B a b) •
          (⟨baxterA g z bd, 1, bd, g * baxterA g z bd * bd⟩ : Weights ℂ).matrix := by
  intro bd
  set denA := a * (1 - g ^ 2 * A ^ 2 * b ^ 2)
  set AI := intR g A B a b / denA
  have hdenA : denA ≠ 0 := mul_ne_zero ha hdA
  have hoc : OnCurve g z AI bd := int_onCurve_simp h1 h2 ht ha hdA
  have hsq : (AI * (1 - g ^ 2 * bd ^ 2) - z * bd) ^ 2 = (baxterS g z bd) ^ 2 := by
    rw [baxterS_sq hrad]
    dsimp [OnCurve] at hoc
    dsimp [baxterRad]
    linear_combination (1 - g ^ 2 * bd ^ 2) * hoc
  have hAI : AI = baxterA g z bd := by
    have heq := eq_of_sq_eq_of_re_pos hsq hre_lhs hre_s
    unfold baxterA
    apply (eq_div_iff hden).mpr
    linear_combination heq
  refine ⟨hAI, ?_⟩
  have hlt_eq : intL g A B a b * intT g A B a b = intS A B a b * denA := int_lt_factor h1 h2
  have hpar : intR g A B a b * intS A B a b =
      (intL g A B a b * intT g A B a b) * baxterA g z bd := by
    rw [hlt_eq, ← hAI]
    dsimp [AI]
    field_simp [hdenA]
  have hex : intL g A B a b * intU A B a b = (intL g A B a b * intT g A B a b) * bd := by
    dsimp [bd]
    field_simp [ht]
  have hpf : intR g A B a b * intV g A B a b =
      (intL g A B a b * intT g A B a b) * (g * baxterA g z bd * bd) := by
    have hp := int_pairFlip h1 h2
    apply mul_right_cancel₀ ht
    calc
      intR g A B a b * intV g A B a b * intT g A B a b
          = intR g A B a b * (intV g A B a b * intT g A B a b) := by ring
      _ = intR g A B a b * (g * intS A B a b * intU A B a b) := by rw [hp]
      _ = g * (intR g A B a b * intS A B a b) * intU A B a b := by ring
      _ = g * ((intL g A B a b * intT g A B a b) * baxterA g z bd) * intU A B a b := by rw [hpar]
      _ = (intL g A B a b * intT g A B a b) * (g * baxterA g z bd * bd) * intT g A B a b := by
          dsimp [bd]; field_simp [ht]
  ext ⟨i, j⟩ ⟨k, l⟩
  change (⟨intR g A B a b * intS A B a b, intL g A B a b * intT g A B a b,
      intL g A B a b * intU A B a b, intR g A B a b * intV g A B a b⟩ : Weights ℂ).matrix
      (i, j) (k, l) =
    (intL g A B a b * intT g A B a b) *
      (⟨baxterA g z bd, 1, bd, g * baxterA g z bd * bd⟩ : Weights ℂ).matrix (i, j) (k, l)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Weights.matrix, hpar, hex, hpf]

private theorem hasDerivAt_baxterBdiff_left {g z b₁ b₂ : ℂ}
    (hslit1 : baxterRad g z b₁ ∈ Complex.slitPlane) (hden1 : 1 - g ^ 2 * b₁ ^ 2 ≠ 0)
    (hrad2 : baxterRad g z b₂ ≠ 0) (hden2 : 1 - g ^ 2 * b₂ ^ 2 ≠ 0)
    (ht : intT g (baxterA g z b₁) b₁ (baxterA g z b₂) b₂ ≠ 0)
    (ha : baxterA g z b₂ ≠ 0) (hdA : 1 - g ^ 2 * baxterA g z b₁ ^ 2 * b₂ ^ 2 ≠ 0)
    (hden_bd : 1 - g ^ 2 * baxterBdiff g z b₁ b₂ ^ 2 ≠ 0)
    (hrad_bd : baxterRad g z (baxterBdiff g z b₁ b₂) ≠ 0)
    (hre_lhs : 0 < ((intR g (baxterA g z b₁) b₁ (baxterA g z b₂) b₂ /
      (baxterA g z b₂ * (1 - g ^ 2 * baxterA g z b₁ ^ 2 * b₂ ^ 2))) *
      (1 - g ^ 2 * baxterBdiff g z b₁ b₂ ^ 2) -
      z * baxterBdiff g z b₁ b₂).re)
    (hre_s : 0 < (baxterS g z (baxterBdiff g z b₁ b₂)).re) :
    HasDerivAt (fun w => baxterBdiff g z w b₂)
      (baxterS g z (baxterBdiff g z b₁ b₂) / baxterS g z b₁) b₁ := by
  have hrad1 : baxterRad g z b₁ ≠ 0 := Complex.slitPlane_ne_zero hslit1
  have hS1_ne : baxterS g z b₁ ≠ 0 := Complex.exp_ne_zero _
  have h1 : OnCurve g z (baxterA g z b₁) b₁ := baxter_onCurve hrad1 hden1
  have h2 : OnCurve g z (baxterA g z b₂) b₂ := baxter_onCurve hrad2 hden2
  have hAI : intR g (baxterA g z b₁) b₁ (baxterA g z b₂) b₂ /
      (baxterA g z b₂ * (1 - g ^ 2 * baxterA g z b₁ ^ 2 * b₂ ^ 2)) =
      baxterA g z (baxterBdiff g z b₁ b₂) :=
    (int_eq_smul_baxterBraid h1 h2 ht ha hdA hden_bd hrad_bd hre_lhs hre_s).1
  have hA1_d := hasDerivAt_baxterA hslit1 hden1
  have hnum_d : HasDerivAt (fun w => w * baxterA g z b₂ - baxterA g z w * b₂)
      (1 * baxterA g z b₂ - ((z * baxterA g z b₁ - b₁ + g ^ 2 * baxterA g z b₁ ^ 2 * b₁) /
        baxterS g z b₁) * b₂) b₁ :=
    ((hasDerivAt_id b₁).mul_const _).sub (hA1_d.mul_const _)
  have hden_d : HasDerivAt (fun w => 1 - g ^ 2 * baxterA g z w * w * baxterA g z b₂ * b₂)
      (-(g ^ 2 * (((z * baxterA g z b₁ - b₁ + g ^ 2 * baxterA g z b₁ ^ 2 * b₁) /
          baxterS g z b₁) * b₁ + baxterA g z b₁ * 1) * baxterA g z b₂ * b₂)) b₁ := by
    have hprod := (hA1_d.mul (hasDerivAt_id b₁)).const_mul (g ^ 2)
    have hprod' := (hprod.mul_const (baxterA g z b₂)).mul_const b₂
    convert HasDerivAt.const_sub 1 hprod' using 1
    · funext w; dsimp; ring
    · rfl
  have hd := hnum_d.div hden_d ht
  convert hd using 1
  · funext w; rfl
  · set A₁ := baxterA g z b₁
    set A₂ := baxterA g z b₂
    set t := intT g A₁ b₁ A₂ b₂
    set u := intU A₁ b₁ A₂ b₂
    set denA := A₂ * (1 - g ^ 2 * A₁ ^ 2 * b₂ ^ 2)
    have hdenA : denA ≠ 0 := mul_ne_zero ha hdA
    have hS1 := baxterS_eq_linear (g := g) (z := z) hden1
    have hSbd := baxterS_eq_linear (g := g) (z := z) hden_bd
    rw [← hAI] at hSbd
    change baxterS g z (baxterBdiff g z b₁ b₂) =
      intR g A₁ b₁ A₂ b₂ / denA * (1 - g ^ 2 * (u / t) ^ 2) - z * (u / t) at hSbd
    rw [hSbd]
    have ht' : 1 - g ^ 2 * A₁ * b₁ * A₂ * b₂ ≠ 0 := ht
    have hgoal : (intR g A₁ b₁ A₂ b₂ / denA * (1 - g ^ 2 * (u / t) ^ 2) - z * (u / t)) * t ^ 2 =
        ((1 * A₂ - (z * A₁ - b₁ + g ^ 2 * A₁ ^ 2 * b₁) / baxterS g z b₁ * b₂) * t -
          u * -(g ^ 2 * ((z * A₁ - b₁ + g ^ 2 * A₁ ^ 2 * b₁) / baxterS g z b₁ * b₁ + A₁ * 1) *
            A₂ * b₂)) * baxterS g z b₁ := by
      apply mul_right_cancel₀ hdenA
      have hlhs : (intR g A₁ b₁ A₂ b₂ / denA * (1 - g ^ 2 * (u / t) ^ 2) - z * (u / t)) *
          t ^ 2 * denA =
          intR g A₁ b₁ A₂ b₂ * (t ^ 2 - g ^ 2 * u ^ 2) - z * u * t * denA := by
        field_simp [hdenA, ht]
      have hrhs : ((1 * A₂ - (z * A₁ - b₁ + g ^ 2 * A₁ ^ 2 * b₁) / baxterS g z b₁ * b₂) * t -
          u * -(g ^ 2 * ((z * A₁ - b₁ + g ^ 2 * A₁ ^ 2 * b₁) / baxterS g z b₁ * b₁ + A₁ * 1) *
            A₂ * b₂)) * baxterS g z b₁ * denA =
          ((baxterS g z b₁ * A₂ - (z * A₁ - b₁ + g ^ 2 * A₁ ^ 2 * b₁) * b₂) * t +
            u * (g ^ 2 * ((z * A₁ - b₁ + g ^ 2 * A₁ ^ 2 * b₁) * b₁ + baxterS g z b₁ * A₁) *
              A₂ * b₂)) * denA := by
        field_simp [hS1_ne]; ring
      rw [hlhs, hrhs, hS1]
      dsimp [OnCurve] at h1 h2
      dsimp [intR, intT, intU, t, u, denA]
      linear_combination
        -(((-A₁ * A₂ ^ 2 * b₂ ^ 2 * g ^ 2 + A₁ ^ 3 * A₂ ^ 2 * b₂ ^ 4 * g ^ 4) * h1 +
          (A₁ - A₁ ^ 3 * b₂ ^ 2 * g ^ 2) * h2))
    exact (div_eq_div_iff hS1_ne (pow_ne_zero 2 ht')).mpr hgoal

private theorem hasDerivAt_baxterBdiff_right {g z b₁ b₂ : ℂ}
    (hrad1 : baxterRad g z b₁ ≠ 0) (hden1 : 1 - g ^ 2 * b₁ ^ 2 ≠ 0)
    (hslit2 : baxterRad g z b₂ ∈ Complex.slitPlane) (hden2 : 1 - g ^ 2 * b₂ ^ 2 ≠ 0)
    (ht : intT g (baxterA g z b₂) b₂ (baxterA g z b₁) b₁ ≠ 0)
    (ha : baxterA g z b₁ ≠ 0) (hdA : 1 - g ^ 2 * baxterA g z b₂ ^ 2 * b₁ ^ 2 ≠ 0)
    (hden_bd : 1 - g ^ 2 * baxterBdiff g z b₂ b₁ ^ 2 ≠ 0)
    (hrad_bd : baxterRad g z (baxterBdiff g z b₂ b₁) ≠ 0)
    (hre_lhs : 0 < ((intR g (baxterA g z b₂) b₂ (baxterA g z b₁) b₁ /
      (baxterA g z b₁ * (1 - g ^ 2 * baxterA g z b₂ ^ 2 * b₁ ^ 2))) *
      (1 - g ^ 2 * baxterBdiff g z b₂ b₁ ^ 2) -
      z * baxterBdiff g z b₂ b₁).re)
    (hre_s : 0 < (baxterS g z (baxterBdiff g z b₂ b₁)).re) :
    HasDerivAt (fun w => baxterBdiff g z b₁ w)
      (-(baxterS g z (baxterBdiff g z b₁ b₂) / baxterS g z b₂)) b₂ := by
  have hd :=
    (hasDerivAt_baxterBdiff_left hslit2 hden2 hrad1 hden1 ht ha hdA hden_bd hrad_bd hre_lhs hre_s).neg
  have heq : (fun w => baxterBdiff g z b₁ w) = fun w => -baxterBdiff g z w b₁ :=
    funext fun w => baxterBdiff_swap g z b₁ w
  rw [heq]
  convert hd using 1
  rw [baxterBdiff_swap g z b₁ b₂, baxterS_neg]

/-! ### Good analytic neighborhood around `(0, 0)` -/

private def goodSingle (g z b : ℂ) : Prop :=
  baxterRad g z b ∈ Complex.slitPlane ∧ 1 - g ^ 2 * b ^ 2 ≠ 0 ∧ baxterA g z b + 1 ≠ 0 ∧
    baxterA g z b ≠ 0

private def goodPair (g z b₁ b₂ : ℂ) : Prop :=
  goodSingle g z b₁ ∧ goodSingle g z b₂ ∧ goodSingle g z (baxterBdiff g z b₁ b₂) ∧
    intT g (baxterA g z b₁) b₁ (baxterA g z b₂) b₂ ≠ 0 ∧
    intS (baxterA g z b₁) b₁ (baxterA g z b₂) b₂ ≠ 0 ∧
    1 - g ^ 2 * baxterA g z b₁ ^ 2 * b₂ ^ 2 ≠ 0 ∧
    0 < (baxterS g z (baxterBdiff g z b₁ b₂)).re ∧
    0 < ((intR g (baxterA g z b₁) b₁ (baxterA g z b₂) b₂ /
      (baxterA g z b₂ * (1 - g ^ 2 * baxterA g z b₁ ^ 2 * b₂ ^ 2))) *
      (1 - g ^ 2 * baxterBdiff g z b₁ b₂ ^ 2) -
      z * baxterBdiff g z b₁ b₂).re

private theorem exists_good_radii (g z : ℂ) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧
      (∀ b₁ ∈ Metric.ball (0 : ℂ) δ₁, ∀ b₂ ∈ Metric.ball (0 : ℂ) δ₁, goodPair g z b₁ b₂) ∧
      (∀ b₁ ∈ Metric.ball (0 : ℂ) δ₂, ∀ b₂ ∈ Metric.ball (0 : ℂ) δ₂,
        baxterBdiff g z b₁ b₂ ∈ Metric.ball (0 : ℂ) δ₁) := by
  have hS0 : ContinuousAt (baxterS g z) 0 :=
    (analyticAt_baxterS (g := g) (z := z) (by rw [baxterRad_zero]; exact Complex.one_mem_slitPlane)).continuousAt
  have hA0 : ContinuousAt (baxterA g z) 0 :=
    (analyticAt_baxterA (g := g) (z := z) (by rw [baxterRad_zero]; exact Complex.one_mem_slitPlane)
      (by norm_num)).continuousAt
  have hrad0 : ContinuousAt (baxterRad g z) 0 := (analyticAt_baxterRad g z 0).continuousAt
  have hgs_nhds : {b : ℂ | goodSingle g z b} ∈ nhds (0 : ℂ) := by
    have h1 : {b | baxterRad g z b ∈ Complex.slitPlane} ∈ nhds (0 : ℂ) :=
      hrad0.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (by rw [baxterRad_zero]; exact Complex.one_mem_slitPlane))
    have h2 : {b | 1 - g ^ 2 * b ^ 2 ≠ 0} ∈ nhds (0 : ℂ) :=
      (isOpen_ne.preimage ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))))).mem_nhds
        (by norm_num)
    have h3 : {b | baxterA g z b + 1 ≠ 0} ∈ nhds (0 : ℂ) :=
      (hA0.add continuousAt_const).preimage_mem_nhds
        (isOpen_ne.mem_nhds (by change baxterA g z 0 + 1 ≠ 0; rw [baxterA_zero]; norm_num))
    have h4 : {b | baxterA g z b ≠ 0} ∈ nhds (0 : ℂ) :=
      hA0.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [baxterA_zero]; norm_num))
    filter_upwards [h1, h2, h3, h4] with b hb1 hb2 hb3 hb4
    exact ⟨hb1, hb2, hb3, hb4⟩
  have hA1 : ContinuousAt (fun q : ℂ × ℂ => baxterA g z q.1) (0, 0) :=
    ContinuousAt.comp (g := baxterA g z) (f := Prod.fst) (x := ((0 : ℂ), (0 : ℂ)))
      hA0 continuousAt_fst
  have hA2 : ContinuousAt (fun q : ℂ × ℂ => baxterA g z q.2) (0, 0) :=
    ContinuousAt.comp (g := baxterA g z) (f := Prod.snd) (x := ((0 : ℂ), (0 : ℂ)))
      hA0 continuousAt_snd
  have hT_cont : ContinuousAt (fun q : ℂ × ℂ => intT g (baxterA g z q.1) q.1 (baxterA g z q.2) q.2)
      (0, 0) := by
    unfold intT
    exact continuousAt_const.sub
      ((((continuousAt_const.mul hA1).mul continuousAt_fst).mul hA2).mul continuousAt_snd)
  have hU_cont : ContinuousAt (fun q : ℂ × ℂ => intU (baxterA g z q.1) q.1 (baxterA g z q.2) q.2)
      (0, 0) := by
    unfold intU
    exact (continuousAt_fst.mul hA2).sub (hA1.mul continuousAt_snd)
  have hbd_cont : ContinuousAt (fun q : ℂ × ℂ => baxterBdiff g z q.1 q.2) (0, 0) :=
    hU_cont.div hT_cont (by simp [intT, baxterA_zero])
  have hbd0 : baxterBdiff g z 0 0 = 0 := baxterBdiff_self g z 0
  have hS_cont : ContinuousAt (fun q : ℂ × ℂ => intS (baxterA g z q.1) q.1 (baxterA g z q.2) q.2)
      (0, 0) := by
    unfold intS
    exact (hA1.mul hA2).sub (continuousAt_fst.mul continuousAt_snd)
  have hdA_cont : ContinuousAt (fun q : ℂ × ℂ => 1 - g ^ 2 * baxterA g z q.1 ^ 2 * q.2 ^ 2)
      (0, 0) :=
    continuousAt_const.sub ((continuousAt_const.mul (hA1.pow 2)).mul (continuousAt_snd.pow 2))
  have hR_cont : ContinuousAt (fun q : ℂ × ℂ => intR g (baxterA g z q.1) q.1 (baxterA g z q.2) q.2)
      (0, 0) := by
    unfold intR
    exact (hA1.mul hT_cont).add (continuousAt_snd.mul hU_cont)
  have hSbd_cont : ContinuousAt (fun q : ℂ × ℂ => baxterS g z (baxterBdiff g z q.1 q.2)) (0, 0) :=
    ContinuousAt.comp (g := baxterS g z) (f := fun q : ℂ × ℂ => baxterBdiff g z q.1 q.2)
      (x := ((0 : ℂ), (0 : ℂ))) (by simpa [hbd0] using hS0) hbd_cont
  have hlhs_cont : ContinuousAt (fun q : ℂ × ℂ =>
      (intR g (baxterA g z q.1) q.1 (baxterA g z q.2) q.2 /
        (baxterA g z q.2 * (1 - g ^ 2 * baxterA g z q.1 ^ 2 * q.2 ^ 2))) *
        (1 - g ^ 2 * baxterBdiff g z q.1 q.2 ^ 2) -
        z * baxterBdiff g z q.1 q.2) (0, 0) :=
    ((hR_cont.div (hA2.mul hdA_cont) (by simp [baxterA_zero])).mul
      (continuousAt_const.sub (continuousAt_const.mul (hbd_cont.pow 2)))).sub
      (continuousAt_const.mul hbd_cont)
  have hgp_nhds : {q : ℂ × ℂ | goodPair g z q.1 q.2} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
    have p1 : {q : ℂ × ℂ | goodSingle g z q.1} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
      change Prod.fst ⁻¹' {b : ℂ | goodSingle g z b} ∈ nhds ((0 : ℂ), (0 : ℂ))
      exact continuousAt_fst.preimage_mem_nhds hgs_nhds
    have p2 : {q : ℂ × ℂ | goodSingle g z q.2} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
      change Prod.snd ⁻¹' {b : ℂ | goodSingle g z b} ∈ nhds ((0 : ℂ), (0 : ℂ))
      exact continuousAt_snd.preimage_mem_nhds hgs_nhds
    have p3 : {q : ℂ × ℂ | goodSingle g z (baxterBdiff g z q.1 q.2)} ∈ nhds ((0 : ℂ), (0 : ℂ)) := by
      change (fun q : ℂ × ℂ => baxterBdiff g z q.1 q.2) ⁻¹' {b : ℂ | goodSingle g z b} ∈
        nhds ((0 : ℂ), (0 : ℂ))
      exact hbd_cont.preimage_mem_nhds (by simpa [hbd0] using hgs_nhds)
    have p4 : {q : ℂ × ℂ | intT g (baxterA g z q.1) q.1 (baxterA g z q.2) q.2 ≠ 0} ∈
        nhds ((0 : ℂ), (0 : ℂ)) :=
      hT_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp [intT, baxterA_zero]))
    have p4s : {q : ℂ × ℂ | intS (baxterA g z q.1) q.1 (baxterA g z q.2) q.2 ≠ 0} ∈
        nhds ((0 : ℂ), (0 : ℂ)) :=
      hS_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp [intS, baxterA_zero]))
    have p5 : {q : ℂ × ℂ | 1 - g ^ 2 * baxterA g z q.1 ^ 2 * q.2 ^ 2 ≠ 0} ∈
        nhds ((0 : ℂ), (0 : ℂ)) :=
      hdA_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp [baxterA_zero]))
    have p6 : {q : ℂ × ℂ | 0 < (baxterS g z (baxterBdiff g z q.1 q.2)).re} ∈
        nhds ((0 : ℂ), (0 : ℂ)) :=
      (Complex.continuous_re.continuousAt.comp hSbd_cont).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [hbd0, baxterS_zero]))
    have p7 : {q : ℂ × ℂ | 0 < ((intR g (baxterA g z q.1) q.1 (baxterA g z q.2) q.2 /
        (baxterA g z q.2 * (1 - g ^ 2 * baxterA g z q.1 ^ 2 * q.2 ^ 2))) *
        (1 - g ^ 2 * baxterBdiff g z q.1 q.2 ^ 2) -
        z * baxterBdiff g z q.1 q.2).re} ∈ nhds ((0 : ℂ), (0 : ℂ)) :=
      (Complex.continuous_re.continuousAt.comp hlhs_cont).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [intR, intT, intU, baxterA_zero, hbd0]))
    filter_upwards [p1, p2, p3, p4, p4s, p5, p6, p7] with q h1 h2 h3 h4 h4s h5 h6 h7
    exact ⟨h1, h2, h3, h4, h4s, h5, h6, h7⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hgp_nhds
  have hbd_ball : {q : ℂ × ℂ | baxterBdiff g z q.1 q.2 ∈ Metric.ball (0 : ℂ) δ₁} ∈
      nhds ((0 : ℂ), (0 : ℂ)) :=
    hbd_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp [hbd0, hδ₁_pos]))
  obtain ⟨δ₂', hδ₂'_pos, hδ₂'⟩ := Metric.mem_nhds_iff.mp hbd_ball
  let δ₂ := min δ₁ δ₂'
  refine ⟨δ₁, δ₂, hδ₁_pos, lt_min hδ₁_pos hδ₂'_pos, min_le_left _ _, ?_, ?_⟩
  · intro b₁ hb₁ b₂ hb₂
    have hmem : (b₁, b₂) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Metric.mem_ball] using hb₁, by simpa [Metric.mem_ball] using hb₂⟩
    exact hδ₁ hmem
  · intro b₁ hb₁ b₂ hb₂
    have hmem : (b₁, b₂) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) δ₂' := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have h1 : ‖b₁‖ < δ₂ := by simpa [Metric.mem_ball, dist_zero_right] using hb₁
      have h2 : ‖b₂‖ < δ₂ := by simpa [Metric.mem_ball, dist_zero_right] using hb₂
      exact ⟨by simpa [dist_zero_right] using lt_of_lt_of_le h1 (min_le_right _ _),
        by simpa [dist_zero_right] using lt_of_lt_of_le h2 (min_le_right _ _)⟩
    exact hδ₂' hmem

private theorem baxterBdiff_trans {g z : ℂ} {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hle : δ₂ ≤ δ₁)
    (hgp : ∀ b₁ ∈ Metric.ball (0 : ℂ) δ₁, ∀ b₂ ∈ Metric.ball (0 : ℂ) δ₁, goodPair g z b₁ b₂)
    (hmap : ∀ b₁ ∈ Metric.ball (0 : ℂ) δ₂, ∀ b₂ ∈ Metric.ball (0 : ℂ) δ₂,
      baxterBdiff g z b₁ b₂ ∈ Metric.ball (0 : ℂ) δ₁)
    {b₁ b₂ b₃ : ℂ} (hb₁ : b₁ ∈ Metric.ball (0 : ℂ) δ₂) (hb₂ : b₂ ∈ Metric.ball (0 : ℂ) δ₂)
    (hb₃ : b₃ ∈ Metric.ball (0 : ℂ) δ₂) :
    baxterBdiff g z (baxterBdiff g z b₁ b₃) (baxterBdiff g z b₂ b₃) = baxterBdiff g z b₁ b₂ := by
  let F : ℂ → ℂ := fun w => baxterBdiff g z (baxterBdiff g z b₁ w) (baxterBdiff g z b₂ w)
  have hderiv (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) δ₂) : HasDerivAt F 0 w := by
    have hb1' : b₁ ∈ Metric.ball (0 : ℂ) δ₁ := Metric.ball_subset_ball hle hb₁
    have hb2' : b₂ ∈ Metric.ball (0 : ℂ) δ₁ := Metric.ball_subset_ball hle hb₂
    have hw' : w ∈ Metric.ball (0 : ℂ) δ₁ := Metric.ball_subset_ball hle hw
    have hp1 := hgp w hw' b₁ hb1'
    have hp2 := hgp w hw' b₂ hb2'
    have hm1 := hmap b₁ hb₁ w hw
    have hm2 := hmap b₂ hb₂ w hw
    have hp12 := hgp (baxterBdiff g z b₁ w) hm1 (baxterBdiff g z b₂ w) hm2
    have hp21 := hgp (baxterBdiff g z b₂ w) hm2 (baxterBdiff g z b₁ w) hm1
    have hd1 := hasDerivAt_baxterBdiff_right
      (Complex.slitPlane_ne_zero hp1.2.1.1) hp1.2.1.2.1 hp1.1.1 hp1.1.2.1 hp1.2.2.2.1
      hp1.2.1.2.2.2 hp1.2.2.2.2.2.1 hp1.2.2.1.2.1 (Complex.slitPlane_ne_zero hp1.2.2.1.1)
      hp1.2.2.2.2.2.2.2 hp1.2.2.2.2.2.2.1
    have hd2 := hasDerivAt_baxterBdiff_right
      (Complex.slitPlane_ne_zero hp2.2.1.1) hp2.2.1.2.1 hp2.1.1 hp2.1.2.1 hp2.2.2.2.1
      hp2.2.1.2.2.2 hp2.2.2.2.2.2.1 hp2.2.2.1.2.1 (Complex.slitPlane_ne_zero hp2.2.2.1.1)
      hp2.2.2.2.2.2.2.2 hp2.2.2.2.2.2.2.1
    have hL := hasDerivAt_baxterBdiff_left hp12.1.1 hp12.1.2.1
      (Complex.slitPlane_ne_zero hp12.2.1.1) hp12.2.1.2.1 hp12.2.2.2.1 hp12.2.1.2.2.2
      hp12.2.2.2.2.2.1 hp12.2.2.1.2.1 (Complex.slitPlane_ne_zero hp12.2.2.1.1)
      hp12.2.2.2.2.2.2.2 hp12.2.2.2.2.2.2.1
    have hR := hasDerivAt_baxterBdiff_right
      (Complex.slitPlane_ne_zero hp21.2.1.1) hp21.2.1.2.1 hp21.1.1 hp21.1.2.1 hp21.2.2.2.1
      hp21.2.1.2.2.2 hp21.2.2.2.2.2.1 hp21.2.2.1.2.1 (Complex.slitPlane_ne_zero hp21.2.2.1.1)
      hp21.2.2.2.2.2.2.2 hp21.2.2.2.2.2.2.1
    set x₁ := baxterBdiff g z b₁ w
    set x₂ := baxterBdiff g z b₂ w
    set d1 := -(baxterS g z x₁ / baxterS g z w)
    set d2 := -(baxterS g z x₂ / baxterS g z w)
    set dA1 := (z * baxterA g z x₁ - x₁ + g ^ 2 * baxterA g z x₁ ^ 2 * x₁) / baxterS g z x₁
    set dA2 := (z * baxterA g z x₂ - x₂ + g ^ 2 * baxterA g z x₂ ^ 2 * x₂) / baxterS g z x₂
    have hA1_w : HasDerivAt (fun u => baxterA g z (baxterBdiff g z b₁ u)) (dA1 * d1) w := by
      convert (hasDerivAt_baxterA hp12.1.1 hp12.1.2.1).comp w hd1 using 1
      funext u; rfl
    have hA2_w : HasDerivAt (fun u => baxterA g z (baxterBdiff g z b₂ u)) (dA2 * d2) w := by
      convert (hasDerivAt_baxterA hp12.2.1.1 hp12.2.1.2.1).comp w hd2 using 1
      funext u; rfl
    have hnum_w := (hd1.mul hA2_w).sub (hA1_w.mul hd2)
    have hden_w := HasDerivAt.const_sub 1
      ((((hA1_w.const_mul (g ^ 2)).mul hd1).mul hA2_w).mul hd2)
    have hcomp_deriv := hnum_w.div hden_w hp12.2.2.2.1
    have hdx_eq : ((baxterA g z x₂ - dA1 * x₂) * intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ +
        intU (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ * (g ^ 2 *
          (dA1 * x₁ + baxterA g z x₁) * baxterA g z x₂ * x₂)) /
        intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ^ 2 =
        baxterS g z (baxterBdiff g z x₁ x₂) / baxterS g z x₁ := by
      have hfd1 : HasDerivAt (fun u => baxterBdiff g z u x₂)
          (((baxterA g z x₂ - dA1 * x₂) * intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ +
            intU (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ * (g ^ 2 *
              (dA1 * x₁ + baxterA g z x₁) * baxterA g z x₂ * x₂)) /
            intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ^ 2) x₁ := by
        have h1d := ((hasDerivAt_id x₁).mul_const (baxterA g z x₂)).sub
          ((hasDerivAt_baxterA hp12.1.1 hp12.1.2.1).mul_const x₂)
        have h2d := HasDerivAt.const_sub 1
          ((((hasDerivAt_baxterA hp12.1.1 hp12.1.2.1).mul (hasDerivAt_id x₁)).const_mul
            (g ^ 2)).mul_const (baxterA g z x₂) |>.mul_const x₂)
        convert h1d.div h2d (by simpa [intT, mul_assoc] using hp12.2.2.2.1) using 1
        · funext u; dsimp [baxterBdiff, intU, intT]; ring
        · dsimp [intT, intU, dA1]; ring
      exact hfd1.unique hL
    have hdy_eq : ((x₁ * dA2 - baxterA g z x₁) * intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ +
        intU (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ * (g ^ 2 * baxterA g z x₁ * x₁ *
          (dA2 * x₂ + baxterA g z x₂))) /
        intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ^ 2 =
        -(baxterS g z (baxterBdiff g z x₁ x₂) / baxterS g z x₂) := by
      have hfd2 : HasDerivAt (fun v => baxterBdiff g z x₁ v)
          (((x₁ * dA2 - baxterA g z x₁) * intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ +
            intU (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ * (g ^ 2 * baxterA g z x₁ * x₁ *
              (dA2 * x₂ + baxterA g z x₂))) /
            intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ^ 2) x₂ := by
        have h1d := ((hasDerivAt_const x₂ x₁).mul (hasDerivAt_baxterA hp12.2.1.1 hp12.2.1.2.1)).sub
          ((hasDerivAt_const x₂ (baxterA g z x₁)).mul (hasDerivAt_id x₂))
        have h2d := HasDerivAt.const_sub 1
          ((((hasDerivAt_const x₂ (baxterA g z x₁)).const_mul (g ^ 2)).mul
            (hasDerivAt_const x₂ x₁)).mul
            ((hasDerivAt_baxterA hp12.2.1.1 hp12.2.1.2.1).mul (hasDerivAt_id x₂)))
        convert h1d.div h2d (by simpa [intT, mul_assoc] using hp12.2.2.2.1) using 1
        · funext v; dsimp [baxterBdiff, intU, intT]; ring
        · dsimp [intT, intU, dA2]; ring
      exact hfd2.unique hR
    convert hcomp_deriv using 1
    · funext u; rfl
    · have hSw : baxterS g z w ≠ 0 := Complex.exp_ne_zero _
      have hS1 : baxterS g z x₁ ≠ 0 := Complex.exp_ne_zero _
      have hS2 : baxterS g z x₂ ≠ 0 := Complex.exp_ne_zero _
      have ht_ne : intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ≠ 0 := hp12.2.2.2.1
      have hsplit :
          ((d1 * baxterA g z x₂ + x₁ * (dA2 * d2) - (dA1 * d1 * x₂ + baxterA g z x₁ * d2)) *
              intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ -
            intU (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ *
              -(g ^ 2 * (dA1 * d1) * x₁ * baxterA g z x₂ * x₂ +
                g ^ 2 * baxterA g z x₁ * d1 * baxterA g z x₂ * x₂ +
                g ^ 2 * baxterA g z x₁ * x₁ * (dA2 * d2) * x₂ +
                g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * d2)) /
            intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ^ 2 =
          ((baxterA g z x₂ - dA1 * x₂) * intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ +
              intU (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ * (g ^ 2 *
                (dA1 * x₁ + baxterA g z x₁) * baxterA g z x₂ * x₂)) /
              intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ^ 2 * d1 +
          ((x₁ * dA2 - baxterA g z x₁) * intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ +
              intU (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ * (g ^ 2 * baxterA g z x₁ * x₁ *
                (dA2 * x₂ + baxterA g z x₂))) /
              intT g (baxterA g z x₁) x₁ (baxterA g z x₂) x₂ ^ 2 * d2 := by
        field_simp [ht_ne]; ring
      change (0 : ℂ) = _
      dsimp only [intU, intT] at hsplit hdx_eq hdy_eq ⊢
      have hzero :
          ((baxterA g z x₂ - dA1 * x₂) * (1 - g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * x₂) +
            (x₁ * baxterA g z x₂ - baxterA g z x₁ * x₂) * (g ^ 2 *
              (dA1 * x₁ + baxterA g z x₁) * baxterA g z x₂ * x₂)) /
            (1 - g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * x₂) ^ 2 * d1 +
          ((x₁ * dA2 - baxterA g z x₁) * (1 - g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * x₂) +
            (x₁ * baxterA g z x₂ - baxterA g z x₁ * x₂) * (g ^ 2 * baxterA g z x₁ * x₁ *
              (dA2 * x₂ + baxterA g z x₂))) /
            (1 - g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * x₂) ^ 2 * d2 = 0 := by
        rw [hdx_eq, hdy_eq]
        dsimp [d1, d2]
        field_simp [hSw, hS1, hS2]
        ring
      have hmatch :
          ((d1 * baxterA g z x₂ + x₁ * (dA2 * d2) - (dA1 * d1 * x₂ + baxterA g z x₁ * d2)) *
              (1 - g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * x₂) -
            (x₁ * baxterA g z x₂ - baxterA g z x₁ * x₂) *
              -(g ^ 2 * (dA1 * d1) * x₁ * baxterA g z x₂ * x₂ +
                g ^ 2 * baxterA g z x₁ * d1 * baxterA g z x₂ * x₂ +
                g ^ 2 * baxterA g z x₁ * x₁ * (dA2 * d2) * x₂ +
                g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * d2)) /
            (1 - g ^ 2 * baxterA g z x₁ * x₁ * baxterA g z x₂ * x₂) ^ 2 = 0 :=
        hsplit.trans hzero
      convert hmatch.symm using 1
      simp only [x₁, x₂, Pi.mul_apply, Pi.sub_apply]
      ring
  have hconst : F b₃ = F 0 :=
    (convex_ball (0 : ℂ) δ₂).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
        have := (hderiv w hw).hasFDerivAt.fderiv
        simpa using this)
      hb₃ (Metric.mem_ball_self hδ₂)
  simpa [F, baxterBdiff_zero_right] using hconst

/-! ### Eight-vertex operators and the braid identity -/

private def weightsOp (w : Weights ℂ) : Bond :=
  fun s t => w.matrix (s 0, s 1) (t 0, t 1)

private def baxterBraid (g A B : ℂ) : Bond :=
  weightsOp ⟨A, 1, B, g * A * B⟩

private theorem weightsOp_symm (w : Weights ℂ) (a b c d : Fin 2) :
    weightsOp w ![b, a] ![d, c] = weightsOp w ![a, b] ![c, d] := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [weightsOp, Weights.matrix]

private theorem baxterBraid_eq_vertex (g A B : ℂ) (s t i j : Fin 2) :
    baxterBraid g A B ![i, s] ![t, j] = vertex g A B s t i j := by
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [baxterBraid, weightsOp, vertex, weights, Weights.matrix]

private theorem braid_of_local_exchange {g z A B a b : ℂ}
    (h1 : OnCurve g z A B) (h2 : OnCurve g z a b) :
    let I := weightsOp (intertwiner g A B a b)
    let C₁ := baxterBraid g A B
    let C₂ := baxterBraid g a b
    rightBond I * leftBond C₁ * rightBond C₂ = leftBond C₂ * rightBond C₁ * leftBond I := by
  intro I C₁ C₂
  ext x y
  obtain ⟨s, i, j, rfl⟩ : ∃ s i j, x = ![s, i, j] :=
    ⟨x 0, x 1, x 2, funext fun r => by fin_cases r <;> rfl⟩
  obtain ⟨k, l, t, rfl⟩ : ∃ k l t, y = ![k, l, t] :=
    ⟨y 0, y 1, y 2, funext fun r => by fin_cases r <;> rfl⟩
  have hsum_triple (f : (Fin 3 → Fin 2) → ℂ) :
      ∑ r : Fin 3 → Fin 2, f r = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
    let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2]
        invFun := fun r => (r 0, r 1, r 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun r => funext fun u => by fin_cases u <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  have lhs_eq : (rightBond I * leftBond C₁ * rightBond C₂) ![s, i, j] ![k, l, t] =
      ((intertwiner g A B a b).matrix * doubleVertex g A B a b s t) (i, j) (k, l) := by
    have hI (p q : Fin 2) : I ![i, j] ![p, q] = (intertwiner g A B a b).matrix (i, j) (p, q) := rfl
    have hC1 (a' b' c' d' : Fin 2) : C₁ ![a', b'] ![c', d'] = vertex g A B a' d' b' c' := by
      change baxterBraid g A B ![a', b'] ![c', d'] = vertex g A B a' d' b' c'
      unfold baxterBraid
      rw [weightsOp_symm]
      exact baxterBraid_eq_vertex g A B a' d' b' c'
    have hC2 (a' b' c' d' : Fin 2) : C₂ ![a', b'] ![c', d'] = vertex g a b a' d' b' c' := by
      change baxterBraid g a b ![a', b'] ![c', d'] = vertex g a b a' d' b' c'
      unfold baxterBraid
      rw [weightsOp_symm]
      exact baxterBraid_eq_vertex g a b a' d' b' c'
    simp only [Matrix.mul_apply, hsum_triple, leftBond_apply, rightBond_apply,
      Fintype.sum_prod_type, doubleVertex, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_mul, mul_ite, zero_mul,
      mul_zero, Fin.reduceEq, ↓reduceIte, hI, hC1, hC2]
    fin_cases s <;> fin_cases t <;> fin_cases k <;> fin_cases l <;> simp <;> ring
  have rhs_eq : (leftBond C₂ * rightBond C₁ * leftBond I) ![s, i, j] ![k, l, t] =
      (doubleVertex g a b A B s t * (intertwiner g A B a b).matrix) (i, j) (k, l) := by
    have hI (p q : Fin 2) : I ![p, q] ![k, l] = (intertwiner g A B a b).matrix (p, q) (k, l) := rfl
    have hC2 (a' b' c' d' : Fin 2) : C₂ ![a', b'] ![c', d'] = vertex g a b a' d' b' c' := by
      change baxterBraid g a b ![a', b'] ![c', d'] = vertex g a b a' d' b' c'
      unfold baxterBraid
      rw [weightsOp_symm]
      exact baxterBraid_eq_vertex g a b a' d' b' c'
    have hC1 (a' b' c' d' : Fin 2) : C₁ ![a', b'] ![c', d'] = vertex g A B a' d' b' c' := by
      change baxterBraid g A B ![a', b'] ![c', d'] = vertex g A B a' d' b' c'
      unfold baxterBraid
      rw [weightsOp_symm]
      exact baxterBraid_eq_vertex g A B a' d' b' c'
    simp only [Matrix.mul_apply, hsum_triple, leftBond_apply, rightBond_apply,
      Fintype.sum_prod_type, doubleVertex, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_mul, mul_ite, zero_mul,
      mul_zero, Fin.reduceEq, ↓reduceIte, hI, hC1, hC2]
    fin_cases s <;> fin_cases t <;> fin_cases j <;> fin_cases l <;> simp
  rw [lhs_eq, rhs_eq, local_exchange h1 h2 s t]

/-! ### Normalized two-parameter R-matrix witness -/

private def xyzCore (g z α : ℂ) (p : ℂ × ℂ) : Bond :=
  let bd := baxterBdiff g z (Complex.I * α * p.1) (Complex.I * α * p.2)
  let A := baxterA g z bd
  (2 / (A + 1)) • baxterBraid g A bd

private theorem weightsOp_eq_pauli (a b c d : ℂ) :
    weightsOp ⟨a, b, c, d⟩ =
      ((a + b) / 2) • (1 : Bond) +
      ((a - b) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z) +
      ((c + d) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
      ((c - d) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) := by
  ext s t
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = ![i, j] := ⟨s 0, s 1, funext fun r => by fin_cases r <;> rfl⟩
  obtain ⟨k, l, rfl⟩ : ∃ k l, t = ![k, l] := ⟨t 0, t 1, funext fun r => by fin_cases r <;> rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [weightsOp, Weights.matrix, PauliString.toOp, Pauli.matrix, Fin.prod_univ_two,
      Matrix.one_apply, funext_iff, Fin.forall_fin_succ, Complex.I_mul_I] <;> ring

private theorem baxterBraid_one_zero (g : ℂ) : baxterBraid g 1 0 = (1 : Bond) := by
  ext s t
  obtain ⟨i, j, rfl⟩ : ∃ i j, s = ![i, j] := ⟨s 0, s 1, funext fun r => by fin_cases r <;> rfl⟩
  obtain ⟨k, l, rfl⟩ : ∃ k l, t = ![k, l] := ⟨t 0, t 1, funext fun r => by fin_cases r <;> rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [baxterBraid, weightsOp, Weights.matrix, funext_iff, Fin.forall_fin_succ]

private theorem xyzCore_regular (g z α w : ℂ) : xyzCore g z α (w, w) = 1 := by
  simp [xyzCore, baxterBdiff_self, baxterA_zero, baxterBraid_one_zero,
    show (2 : ℂ) / (1 + 1) = 1 by norm_num]

private theorem analyticAt_weightsOp {fa fb fc fd : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (ha : AnalyticAt ℂ fa p) (hb : AnalyticAt ℂ fb p)
    (hc : AnalyticAt ℂ fc p) (hd : AnalyticAt ℂ fd p) :
    AnalyticAt ℂ (fun q => weightsOp ⟨fa q, fb q, fc q, fd q⟩) p := by
  have heq : (fun q => weightsOp ⟨fa q, fb q, fc q, fd q⟩) =
      fun q =>
        ((fa q + fb q) / 2) • (1 : Bond) +
        ((fa q - fb q) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z) +
        ((fc q + fd q) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
        ((fc q - fd q) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) :=
    funext fun q => weightsOp_eq_pauli (fa q) (fb q) (fc q) (fd q)
  rw [heq]
  exact ((((ha.add hb).div_const.smul analyticAt_const).add
    ((ha.sub hb).div_const.smul analyticAt_const)).add
    ((hc.add hd).div_const.smul analyticAt_const)).add
    ((hc.sub hd).div_const.smul analyticAt_const)

private theorem analyticAt_xyzCore {g z α : ℂ} {p : ℂ × ℂ}
    (hgp : goodPair g z (Complex.I * α * p.1) (Complex.I * α * p.2)) :
    AnalyticAt ℂ (xyzCore g z α) p := by
  have hb1 : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.I * α * q.1) p :=
    analyticAt_const.mul analyticAt_fst
  have hb2 : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.I * α * q.2) p :=
    analyticAt_const.mul analyticAt_snd
  have hA1 : AnalyticAt ℂ (fun q : ℂ × ℂ => baxterA g z (Complex.I * α * q.1)) p :=
    AnalyticAt.comp (g := baxterA g z) (f := fun q : ℂ × ℂ => Complex.I * α * q.1)
      (analyticAt_baxterA hgp.1.1 hgp.1.2.1) hb1
  have hA2 : AnalyticAt ℂ (fun q : ℂ × ℂ => baxterA g z (Complex.I * α * q.2)) p :=
    AnalyticAt.comp (g := baxterA g z) (f := fun q : ℂ × ℂ => Complex.I * α * q.2)
      (analyticAt_baxterA hgp.2.1.1 hgp.2.1.2.1) hb2
  have hbd : AnalyticAt ℂ (fun q : ℂ × ℂ => baxterBdiff g z (Complex.I * α * q.1)
      (Complex.I * α * q.2)) p :=
    ((hb1.mul hA2).sub (hA1.mul hb2)).div
      (analyticAt_const.sub ((((analyticAt_const.mul hA1).mul hb1).mul hA2).mul hb2))
      hgp.2.2.2.1
  have hA : AnalyticAt ℂ (fun q : ℂ × ℂ => baxterA g z
      (baxterBdiff g z (Complex.I * α * q.1) (Complex.I * α * q.2))) p :=
    AnalyticAt.comp (g := baxterA g z)
      (f := fun q : ℂ × ℂ => baxterBdiff g z (Complex.I * α * q.1) (Complex.I * α * q.2))
      (analyticAt_baxterA hgp.2.2.1.1 hgp.2.2.1.2.1) hbd
  have hsc : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      (2 : ℂ) / (baxterA g z (baxterBdiff g z (Complex.I * α * q.1) (Complex.I * α * q.2)) + 1)) p :=
    analyticAt_const.div (hA.add analyticAt_const) hgp.2.2.1.2.2.1
  have hmat := analyticAt_weightsOp
    (fb := fun _ : ℂ × ℂ => (1 : ℂ))
    (fd := fun q : ℂ × ℂ => g * baxterA g z (baxterBdiff g z (Complex.I * α * q.1)
      (Complex.I * α * q.2)) * baxterBdiff g z (Complex.I * α * q.1) (Complex.I * α * q.2))
    hA analyticAt_const hbd (((analyticAt_const (v := g)).mul hA).mul hbd)
  exact hsc.smul hmat

private theorem xyzCore_braid {g z α : ℂ} {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hle : δ₂ ≤ δ₁)
    (hgp : ∀ b₁ ∈ Metric.ball (0 : ℂ) δ₁, ∀ b₂ ∈ Metric.ball (0 : ℂ) δ₁, goodPair g z b₁ b₂)
    (hmap : ∀ b₁ ∈ Metric.ball (0 : ℂ) δ₂, ∀ b₂ ∈ Metric.ball (0 : ℂ) δ₂,
      baxterBdiff g z b₁ b₂ ∈ Metric.ball (0 : ℂ) δ₁)
    {u v w : ℂ}
    (hu : Complex.I * α * u ∈ Metric.ball (0 : ℂ) δ₂)
    (hv : Complex.I * α * v ∈ Metric.ball (0 : ℂ) δ₂)
    (hw : Complex.I * α * w ∈ Metric.ball (0 : ℂ) δ₂) :
    Braid (xyzCore g z α) u v w := by
  set b₁ := Complex.I * α * u
  set b₂ := Complex.I * α * v
  set b₃ := Complex.I * α * w
  set bd13 := baxterBdiff g z b₁ b₃
  set bd23 := baxterBdiff g z b₂ b₃
  set bd12 := baxterBdiff g z b₁ b₂
  have hm13 : bd13 ∈ Metric.ball (0 : ℂ) δ₁ := hmap b₁ hu b₃ hw
  have hm23 : bd23 ∈ Metric.ball (0 : ℂ) δ₁ := hmap b₂ hv b₃ hw
  have hgp_pair := hgp bd13 hm13 bd23 hm23
  have h1 : OnCurve g z (baxterA g z bd13) bd13 :=
    baxter_onCurve (Complex.slitPlane_ne_zero hgp_pair.1.1) hgp_pair.1.2.1
  have h2 : OnCurve g z (baxterA g z bd23) bd23 :=
    baxter_onCurve (Complex.slitPlane_ne_zero hgp_pair.2.1.1) hgp_pair.2.1.2.1
  have htrans : baxterBdiff g z bd13 bd23 = bd12 := baxterBdiff_trans hδ₂ hle hgp hmap hu hv hw
  have hI_mat := (int_eq_smul_baxterBraid h1 h2 hgp_pair.2.2.2.1 hgp_pair.2.1.2.2.2
    hgp_pair.2.2.2.2.2.1 hgp_pair.2.2.1.2.1 (Complex.slitPlane_ne_zero hgp_pair.2.2.1.1)
    hgp_pair.2.2.2.2.2.2.2 hgp_pair.2.2.2.2.2.2.1).2
  change (intertwiner g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23).matrix =
    (intL g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23 *
      intT g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23) •
      (⟨baxterA g z (baxterBdiff g z bd13 bd23), 1, baxterBdiff g z bd13 bd23,
        g * baxterA g z (baxterBdiff g z bd13 bd23) * baxterBdiff g z bd13 bd23⟩ : Weights ℂ).matrix
    at hI_mat
  rw [htrans] at hI_mat
  set κ := intL g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23 *
    intT g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23
  have hκ_ne : κ ≠ 0 := by
    change intL g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23 *
      intT g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23 ≠ 0
    rw [int_lt_factor h1 h2]
    exact mul_ne_zero hgp_pair.2.2.2.2.1 (mul_ne_zero hgp_pair.2.1.2.2.2 hgp_pair.2.2.2.2.2.1)
  have hI_op : weightsOp (intertwiner g (baxterA g z bd13) bd13 (baxterA g z bd23) bd23) =
      κ • baxterBraid g (baxterA g z bd12) bd12 := by
    ext s t
    exact congrFun (congrFun hI_mat (s 0, s 1)) (t 0, t 1)
  have hbr := braid_of_local_exchange h1 h2
  dsimp only at hbr
  rw [hI_op] at hbr
  simp only [leftBond, rightBond, Op.embed_smul, smul_mul_assoc, mul_smul_comm] at hbr
  have hbr' : rightBond (baxterBraid g (baxterA g z bd12) bd12) *
      leftBond (baxterBraid g (baxterA g z bd13) bd13) *
      rightBond (baxterBraid g (baxterA g z bd23) bd23) =
      leftBond (baxterBraid g (baxterA g z bd23) bd23) *
      rightBond (baxterBraid g (baxterA g z bd13) bd13) *
      leftBond (baxterBraid g (baxterA g z bd12) bd12) :=
    smul_right_injective Triple hκ_ne hbr
  simp only [Braid, xyzCore, leftBond, rightBond, Op.embed_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  exact congrArg₂ (· • ·) (by ring) hbr'

private theorem diag_bondDensity (x y t : ℝ) :
    bondDensity ⟨Matrix.diagonal ![x, y, t], 0⟩ =
      (x : ℂ) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
      (y : ℂ) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) +
      (t : ℂ) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z) := by
  have pair (a : Pauli) : (![a, a] : Fin 2 → Pauli) = fun _ => a :=
    funext fun i => by fin_cases i <;> rfl
  simp [bondDensity, Matrix.diagonal, Fin.sum_univ_three, axis, pair]

private theorem xyzCore_density {x y t : ℝ} (hsum : x + y ≠ 0) {τ : ℝ}
    (hgp : goodPair (((x - y) / (x + y) : ℝ) : ℂ) ((2 * t / (x + y) : ℝ) : ℂ)
      (Complex.I * ((x + y : ℝ) : ℂ) * (τ : ℂ))
      (Complex.I * ((x + y : ℝ) : ℂ) * (τ : ℂ))) :
    let α : ℂ := ((x + y : ℝ) : ℂ)
    let g : ℂ := (((x - y) / (x + y) : ℝ) : ℂ)
    let z : ℂ := ((2 * t / (x + y) : ℝ) : ℂ)
    density (xyzCore g z α) τ =
      (baxterS g z (Complex.I * α * (τ : ℂ)))⁻¹ •
        bondDensity ⟨Matrix.diagonal ![x, y, t], 0⟩ := by
  intro α g z
  set bτ : ℂ := Complex.I * α * (τ : ℂ)
  have hSτ_ne : baxterS g z bτ ≠ 0 := Complex.exp_ne_zero _
  have hbd_deriv : HasDerivAt (fun u : ℂ => baxterBdiff g z (Complex.I * α * u) bτ)
      (Complex.I * α / baxterS g z bτ) (τ : ℂ) := by
    have hd_bd := hasDerivAt_baxterBdiff_left hgp.1.1 hgp.1.2.1
      (Complex.slitPlane_ne_zero hgp.2.1.1) hgp.2.1.2.1 hgp.2.2.2.1 hgp.2.1.2.2.2
      hgp.2.2.2.2.2.1 hgp.2.2.1.2.1 (Complex.slitPlane_ne_zero hgp.2.2.1.1)
      hgp.2.2.2.2.2.2.2 hgp.2.2.2.2.2.2.1
    have hin : HasDerivAt (fun u : ℂ => Complex.I * α * u) (Complex.I * α) (τ : ℂ) := by
      simpa using (hasDerivAt_id (τ : ℂ)).const_mul (Complex.I * α)
    have hc := hd_bd.comp (τ : ℂ) hin
    rw [baxterBdiff_self, baxterS_zero] at hc
    convert hc using 1
    · funext u; rfl
    · dsimp [α, g, z]; ring
  set k : ℂ := Complex.I * α / baxterS g z bτ
  have hbd0 : baxterBdiff g z (Complex.I * α * (τ : ℂ)) bτ = 0 := baxterBdiff_self g z bτ
  have hA_d : HasDerivAt (fun u : ℂ => baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ))
      (z * k) (τ : ℂ) := by
    have h0 : HasDerivAt (baxterA g z) z 0 := by
      have := hasDerivAt_baxterA (g := g) (z := z) (b := 0)
        (by rw [baxterRad_zero]; exact Complex.one_mem_slitPlane) (by norm_num)
      simpa [baxterA_zero, baxterS_zero] using this
    rw [← hbd0] at h0
    convert h0.comp (τ : ℂ) hbd_deriv using 1
    funext u; rfl
  have hpf_d : HasDerivAt (fun u : ℂ =>
      g * baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ) *
        baxterBdiff g z (Complex.I * α * u) bτ)
      (g * k) (τ : ℂ) := by
    have := (hA_d.const_mul g).mul hbd_deriv
    convert this using 1
    rw [hbd0, baxterA_zero]
    ring
  have hmat_d : HasDerivAt (fun u : ℂ =>
      baxterBraid g (baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ))
        (baxterBdiff g z (Complex.I * α * u) bτ))
      ((z * k / 2) • (1 : Bond) +
       (z * k / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z) +
       ((k + g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
       ((k - g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y)) (τ : ℂ) := by
    have heq : (fun u : ℂ => baxterBraid g (baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ))
        (baxterBdiff g z (Complex.I * α * u) bτ)) =
      fun u : ℂ =>
        ((baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ) + 1) / 2) • (1 : Bond) +
        ((baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ) - 1) / 2) •
          PauliString.toOp (fun _ : Fin 2 => Pauli.Z) +
        ((baxterBdiff g z (Complex.I * α * u) bτ +
          g * baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ) *
            baxterBdiff g z (Complex.I * α * u) bτ) / 2) •
          PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
        ((baxterBdiff g z (Complex.I * α * u) bτ -
          g * baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ) *
            baxterBdiff g z (Complex.I * α * u) bτ) / 2) •
          PauliString.toOp (fun _ : Fin 2 => Pauli.Y) :=
      funext fun u => weightsOp_eq_pauli _ _ _ _
    rw [heq]
    have h1 := ((hA_d.add_const 1).div_const 2).smul_const (1 : Bond)
    have h2 := ((hA_d.sub_const 1).div_const 2).smul_const
      (PauliString.toOp (fun _ : Fin 2 => Pauli.Z))
    have h3 := ((hbd_deriv.add hpf_d).div_const 2).smul_const
      (PauliString.toOp (fun _ : Fin 2 => Pauli.X))
    have h4 := ((hbd_deriv.sub hpf_d).div_const 2).smul_const
      (PauliString.toOp (fun _ : Fin 2 => Pauli.Y))
    exact ((h1.add h2).add h3).add h4
  have hsc_d : HasDerivAt (fun u : ℂ =>
      (2 : ℂ) / (baxterA g z (baxterBdiff g z (Complex.I * α * u) bτ) + 1))
      (-(z * k / 2)) (τ : ℂ) := by
    have hd := (hasDerivAt_const (τ : ℂ) (2 : ℂ)).div (hA_d.add_const 1)
      (by rw [hbd0, baxterA_zero]; norm_num)
    convert hd using 1
    rw [hbd0, baxterA_zero]; ring
  have hfull := hsc_d.smul hmat_d
  unfold density xyzCore
  erw [hfull.deriv]
  rw [hbd0, baxterA_zero, baxterBraid_one_zero, show (2 : ℂ) / (1 + 1) = 1 by norm_num, one_smul,
    diag_bondDensity]
  have hsum_ne : (x + y : ℂ) ≠ 0 := by exact_mod_cast hsum
  have hx_eq : (-Complex.I) * ((k + g * k) / 2) = (baxterS g z bτ)⁻¹ * (x : ℂ) := by
    dsimp [k, α, g]; push_cast; field_simp [hSτ_ne, hsum_ne]; rw [Complex.I_sq]; ring
  have hy_eq : (-Complex.I) * ((k - g * k) / 2) = (baxterS g z bτ)⁻¹ * (y : ℂ) := by
    dsimp [k, α, g]; push_cast; field_simp [hSτ_ne, hsum_ne]; rw [Complex.I_sq]; ring
  have hz_eq : (-Complex.I) * (z * k / 2) = (baxterS g z bτ)⁻¹ * (t : ℂ) := by
    dsimp [k, α, z]; push_cast; field_simp [hSτ_ne, hsum_ne]; rw [Complex.I_sq]; ring
  have hlin : (-Complex.I) • (((z * k / 2) • (1 : Bond) +
      (z * k / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z)) +
      ((k + g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
      ((k - g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) +
      -(z * k / 2) • (1 : Bond)) =
      (-Complex.I * ((k + g * k) / 2)) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
      (-Complex.I * ((k - g * k) / 2)) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) +
      (-Complex.I * (z * k / 2)) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z) := by
    have hcancel : (z * k / 2) • (1 : Bond) + -(z * k / 2) • (1 : Bond) = 0 := by
      rw [← add_smul, add_neg_cancel, zero_smul]
    calc
      (-Complex.I) • (((z * k / 2) • (1 : Bond) +
          (z * k / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z)) +
          ((k + g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
          ((k - g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) +
          -(z * k / 2) • (1 : Bond))
          = (-Complex.I) • (((z * k / 2) • (1 : Bond) + -(z * k / 2) • (1 : Bond)) +
              (((k + g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
               ((k - g * k) / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) +
               (z * k / 2) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z))) := by
            congr 1; abel
      _ = (-Complex.I * ((k + g * k) / 2)) • PauliString.toOp (fun _ : Fin 2 => Pauli.X) +
            (-Complex.I * ((k - g * k) / 2)) • PauliString.toOp (fun _ : Fin 2 => Pauli.Y) +
            (-Complex.I * (z * k / 2)) • PauliString.toOp (fun _ : Fin 2 => Pauli.Z) := by
            rw [hcancel, zero_add]; simp only [smul_add, smul_smul]
  rw [hlin, hx_eq, hy_eq, hz_eq]
  simp only [smul_add, smul_smul]

private theorem baxterS_real_imag_eq_sqrt (g z α τ : ℝ)
    (hslit : baxterRad (g : ℂ) (z : ℂ) (Complex.I * (α : ℂ) * (τ : ℂ)) ∈ Complex.slitPlane) :
    baxterS (g : ℂ) (z : ℂ) (Complex.I * (α : ℂ) * (τ : ℂ)) =
      (Real.sqrt (1 - (z ^ 2 - 1 - g ^ 2) * (α * τ) ^ 2 + g ^ 2 * (α * τ) ^ 4) : ℂ) := by
  let r : ℝ := 1 - (z ^ 2 - 1 - g ^ 2) * (α * τ) ^ 2 + g ^ 2 * (α * τ) ^ 4
  have hrad : baxterRad (g : ℂ) (z : ℂ) (Complex.I * (α : ℂ) * (τ : ℂ)) = (r : ℂ) := by
    dsimp [baxterRad, r]
    push_cast
    have hsq : (Complex.I * (α : ℂ) * (τ : ℂ)) ^ 2 = -((α : ℂ) * (τ : ℂ)) ^ 2 := by
      have := Complex.I_sq
      linear_combination ((α : ℂ) * (τ : ℂ)) ^ 2 * this
    rw [show (Complex.I * (α : ℂ) * (τ : ℂ)) ^ 4 =
        ((Complex.I * (α : ℂ) * (τ : ℂ)) ^ 2) ^ 2 by ring, hsq]
    ring
  rw [hrad] at hslit
  have hr : 0 < r := by
    rcases hslit with h | h
    · simpa using h
    · simp at h
  rw [baxterS, hrad, ← Complex.ofReal_log hr.le]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  ring_nf

/-! ### Pulling back along an oriented spin frame -/

private theorem inverse_adjoint {O : Matrix (Fin 3) (Fin 3) ℝ}
    {S T : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    (back : ∀ a, T * (axis a).matrix * S = spin (O.col a)) {N : ℕ} (Q : Op (Fin 2) (Fin N)) :
    (conj T S Q).conjTranspose = conj T S Q.conjTranspose := by
  have spin_herm (v : Fin 3 → ℝ) : (spin v).IsHermitian := by
    have : spin v = ReshetikhinFamily.axisMatrix v := rfl
    rw [this]
    exact axisMatrix_isHermitian v
  have axes (w : Pauli) : (T * w.matrix * S).IsHermitian := by
    cases w with
    | I => simp [Pauli.matrix, inv]
    | X => exact (back 0).symm ▸ spin_herm (O.col 0)
    | Y => exact (back 1).symm ▸ spin_herm (O.col 1)
    | Z => exact (back 2).symm ▸ spin_herm (O.col 2)
  have hQ : Q ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix N)) := by
    rw [PauliWord.span_all]
    exact Submodule.mem_top
  induction hQ using Submodule.span_induction with
  | mem A h =>
    obtain ⟨w, rfl⟩ := h
    rw [show w.matrix.conjTranspose = w.matrix from PauliString.toOp_isHermitian w]
    change (conj T S (Op.tensor fun i => (w i).matrix)).conjTranspose =
      conj T S (Op.tensor fun i => (w i).matrix)
    rw [conj_tensor, Op.tensor_conjTranspose]
    exact congrArg Op.tensor (funext fun i => (axes (w i)).eq)
  | zero => simp
  | add _ _ _ _ ha hb => simp only [conj_add, Matrix.conjTranspose_add, ha, hb]
  | smul a _ _ ha => simp only [conj_smul, Matrix.conjTranspose_smul, ha]

private def conjChecked (T S : Matrix (Fin 2) (Fin 2) ℂ) (C : Checked 2) : Checked 2 :=
  fun z => conj T S (C z)

private theorem conjChecked_analytic (T S : Matrix (Fin 2) (Fin 2) ℂ) {C : Checked 2}
    {p : ℂ × ℂ} (hC : AnalyticAt ℂ C p) : AnalyticAt ℂ (conjChecked T S C) p :=
  (analyticAt_const.mul hC).mul analyticAt_const

private theorem conjChecked_regular {T S : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    {C : Checked 2} {z : ℂ} (hC : C (z, z) = 1) : conjChecked T S C (z, z) = 1 := by
  rw [conjChecked, hC]
  exact conj_one inv

private theorem conjChecked_braid {T S : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    {C : Checked 2} {u v w : ℂ} (hC : Braid C u v w) : Braid (conjChecked T S C) u v w := by
  have lb (A : Bond) : leftBond (conj T S A) = conj T S (leftBond A) :=
    (conj_embed inv _ A).symm
  have rb (A : Bond) : rightBond (conj T S A) = conj T S (rightBond A) :=
    (conj_embed inv _ A).symm
  unfold Braid at hC ⊢
  simp only [conjChecked, lb, rb, ← conj_mul inv]
  exact congrArg (conj T S) hC

private theorem density_conjChecked (T S : Matrix (Fin 2) (Fin 2) ℂ) {C : Checked 2} (τ : ℝ)
    (hC : AnalyticAt ℂ C (τ, τ)) :
    density (conjChecked T S C) τ = conj T S (density C τ) := by
  have diff : DifferentiableAt ℂ (fun u : ℂ => C (u, (τ : ℂ))) τ := by
    have hp : DifferentiableAt ℂ (fun u : ℂ => (u, (τ : ℂ))) (τ : ℂ) :=
      differentiableAt_id.prodMk (differentiableAt_const (τ : ℂ))
    exact DifferentiableAt.comp (g := C) (f := fun u : ℂ => (u, (τ : ℂ))) (τ : ℂ)
      hC.differentiableAt hp
  have d := (diff.hasDerivAt.const_mul (Op.tensor fun _ : Fin 2 => T)).mul_const
    (Op.tensor fun _ : Fin 2 => S)
  unfold density conjChecked
  erw [d.deriv]
  rw [conj, Matrix.mul_smul, Matrix.smul_mul]
  rfl

private theorem isBondDensity_conj {p q : Parameters} {O : Matrix (Fin 3) (Fin 3) ℝ}
    {S T : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    (back : ∀ a, T * (axis a).matrix * S = spin (O.col a))
    (frame : ∀ N, conj T S (hamiltonian .periodic q N) = hamiltonian .periodic p N)
    {h : Bond} (hq : IsBondDensity (periodic.family q) h) :
    IsBondDensity (periodic.family p) (conj T S h) := by
  refine ⟨(inverse_adjoint inv back h).trans (congrArg (conj T S) hq.1.eq), fun N hN h₂ => ?_⟩
  have e : Chain.translationSum .periodic h₂ h = hamiltonian .periodic q N := hq.2 N hN h₂
  change Chain.translationSum .periodic h₂ (conj T S h) = hamiltonian .periodic p N
  rw [← frame N, ← e]
  simp only [Chain.translationSum, conj_sum, conj_embed inv]

end XYZZeroField

open XYZZeroField in
/-- The periodic zero-field XYZ chain admits a local analytic eight-vertex R-matrix
without elliptic functions or Jacobi theta series. -/
public theorem periodicXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.xyzZeroField where
  nonempty := GeneralizedReshetikhinCondition.periodicXYZZeroField.nonempty
  applicable p _ :=
    ⟨⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩, fun h => False.elim (by
        change 2 ≤ 1 at h
        omega)⟩
  satisfies (p : Parameters) hp := by
    obtain ⟨O, x, y, t, orth, orient, hJ, hb, -, -, -, hsum⟩ :=
      LocalConservedQuantityHierarchy.XYZZeroField.exists_frame p hp
    let q : Parameters := ⟨Matrix.diagonal ![x, y, t], 0⟩
    have hq_eq : coordinates p O = q := by
      cases h : coordinates p O
      simp only [q]
      have hJ' : (coordinates p O).J = Matrix.diagonal ![x, y, t] := hJ
      have hb' : (coordinates p O).b = 0 := hb
      rw [h] at hJ' hb'
      exact congrArg₂ Parameters.mk hJ' hb'
    obtain ⟨S, T, invST, axes, bonds⟩ := axes_and_bond_in_frame O orth orient
    have invTS : T * S = 1 := mul_eq_one_comm.mp invST
    have back (a : Fin 3) : T * (axis a).matrix * S = spin (O.col a) := by
      rw [← axes a]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T S, invTS, one_mul, mul_one]
    have hbond_back : conj T S (bondDensity q) = bondDensity p := by
      have hT1 : Op.tensor (fun _ : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
        ext s s'
        simp only [Op.tensor_apply, Matrix.one_apply, funext_iff, Fin.forall_fin_succ,
          Fin.isValue, Fin.prod_univ_two]
        by_cases h0 : s 0 = s' 0 <;> by_cases h1 : s 1 = s' 1 <;> simp [h0, h1]
      rw [← hq_eq, ← bonds p]
      simp only [conj, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Op.tensor fun _ : Fin 2 => T), Op.tensor_mul, invTS, hT1, one_mul,
        mul_one]
    have hframe (N : ℕ) : conj T S (hamiltonian .periodic q N) = hamiltonian .periodic p N := by
      simp only [hamiltonian, q, hp.2.2.2, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
        Finset.sum_const_zero, add_zero]
      split
      · simp only [Chain.translationSum, conj_sum, conj_embed invTS]
        exact Finset.sum_congr rfl fun j _ => congrArg (Op.embed (Chain.shift j _)) hbond_back
      · simp [conj]
    let α : ℝ := x + y
    let g : ℝ := (x - y) / α
    let z : ℝ := 2 * t / α
    obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hle, hgp, hmap⟩ := exists_good_radii (g : ℂ) (z : ℂ)
    let ρ : ℝ := δ₂ / (|α| + 1)
    have hρ : 0 < ρ := div_pos hδ₂ (by positivity)
    have hscale {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) ρ) :
        Complex.I * (α : ℂ) * u ∈ Metric.ball (0 : ℂ) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      calc
        ‖Complex.I * (α : ℂ) * u‖ = |α| * ‖u‖ := by
          simp [Complex.norm_I, Complex.norm_real]
        _ ≤ (|α| + 1) * ‖u‖ := by nlinarith [norm_nonneg u]
        _ < (|α| + 1) * ρ := mul_lt_mul_of_pos_left hu (by positivity)
        _ = δ₂ := mul_div_cancel₀ δ₂ (by positivity)
    let C := conjChecked T S (xyzCore (g : ℂ) (z : ℂ) (α : ℂ))
    have hcore_an {u v : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) ρ) (hv : v ∈ Metric.ball (0 : ℂ) ρ) :
        AnalyticAt ℂ (xyzCore (g : ℂ) (z : ℂ) (α : ℂ)) (u, v) :=
      analyticAt_xyzCore (hgp _ (Metric.ball_subset_ball hle (hscale hu)) _
        (Metric.ball_subset_ball hle (hscale hv)))
    have hq_bond : IsBondDensity (periodic.family q) (bondDensity q) := by
      have hsite0 : Op.site (0 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 2) = 0 := by
        ext s s'; simp [Op.site, Fin.prod_univ_two]
      simpa [fieldBondDensity, q, ReshetikhinFamily.axisMatrix, hsite0] using
        fieldBondDensity_isBondDensity q
    have hbond : IsBondDensity (periodic.family p) (conj T S (bondDensity q)) :=
      isBondDensity_conj invTS back hframe hq_bond
    have hdens_real {τ : ℝ} (hτ : τ ∈ Set.Ioo (-ρ) ρ) :
        density C τ =
          (((Real.sqrt (1 - (z ^ 2 - 1 - g ^ 2) * (α * τ) ^ 2 + g ^ 2 * (α * τ) ^ 4))⁻¹ : ℝ) : ℂ) •
            conj T S (bondDensity q) := by
      have hτb : (τ : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hτ
      have hgpτ := hgp _ (Metric.ball_subset_ball hle (hscale hτb)) _
        (Metric.ball_subset_ball hle (hscale hτb))
      change density (conjChecked T S (xyzCore (g : ℂ) (z : ℂ) (α : ℂ))) τ = _
      rw [density_conjChecked T S τ (hcore_an hτb hτb)]
      erw [xyzCore_density hsum hgpτ]
      rw [baxterS_real_imag_eq_sqrt g z α τ hgpτ.1.1, conj_smul]
      congr 1
      push_cast
      rfl
    have hdens0 : density C 0 = conj T S (bondDensity q) := by
      have h0 : (0 : ℝ) ∈ Set.Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
      simpa using hdens_real h0
    refine ⟨ρ, hρ, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨u, v⟩ ⟨hu, hv⟩
      exact conjChecked_analytic T S (hcore_an hu hv)
    · intro w _
      exact conjChecked_regular invTS (xyzCore_regular _ _ _ w)
    · intro u hu v hv w hw
      exact conjChecked_braid invTS
        (xyzCore_braid hδ₂ hle hgp hmap (hscale hu) (hscale hv) (hscale hw))
    · intro τ hτ
      have isHermitian_real_smul {r : ℝ} {A : Bond} (hA : A.IsHermitian) :
          ((r : ℂ) • A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
        simp
      erw [hdens_real hτ]
      exact isHermitian_real_smul hbond.1
    · erw [hdens0]
      exact hbond
    · obtain ⟨h', hd', hn'⟩ :=
        (GeneralizedReshetikhinCondition.periodicXYZZeroField.applicable p hp).2.2.2
      change GeneralizedReshetikhinCondition.strictPart (density C 0) ≠ 0
      rw [hdens0, strictPart_eq_bondDensity p hbond, ← strictPart_eq_bondDensity p hd']
      exact hn'

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
