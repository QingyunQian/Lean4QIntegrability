module

public import Lean4QIntegrability.Models.AlternatingPXP.Parity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A small-step estimate for the alternating layers

The six- and eight-site probes test individual flips of strength 0, 1 or 2.
Their separating thresholds lie half a unit from these integers. The bounds
below are uniform over Hermitian layers of norm at most 16, so they also apply
when one layer is rescaled or a boundary flip is counted twice.

The Gram matrix is within 1057 x² of 1 + x (A + B). The scalar logarithm
estimate on its spectrum costs at most another 2450 x². The unitary change
of basis moves by at most 64 x. These deliberately loose constants suffice
for all positive steps through 10⁻⁶.
-/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.SmallStep

open MatrixPath Matrix Set NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "M" => Matrix ι ι ℂ

omit [Nonempty ι] in
private lemma spectrum_shift {S : M} (hs : IsSelfAdjoint S) {x : ℝ}
    (hx : x ∈ spectrum ℝ S) : |x - 1| ≤ ‖S - 1‖ := by
  have h := norm_apply_le_norm_cfc (fun y : ℝ => id y - 1) S hx (ha := hs)
  rwa [cfc_sub id (fun _ : ℝ => 1), cfc_id ℝ S hs, cfc_const_one ℝ S hs,
    Real.norm_eq_abs, id_eq] at h

private lemma exp_error {X : M} (h : IsSelfAdjoint X) (hn : ‖X‖ ≤ 1) :
    ‖exp X - 1 - X‖ ≤ ‖X‖ ^ 2 := by
  have eq : cfc (fun x : ℝ => Real.exp x - 1 - id x) X = exp X - 1 - X := by
    rw [cfc_sub (fun x : ℝ => Real.exp x - 1) id, cfc_sub Real.exp (fun _ => 1),
      cfc_id ℝ X h, cfc_const_one ℝ X h, CFC.real_exp_eq_normedSpace_exp h]
  rw [← eq]
  apply norm_cfc_le (sq_nonneg _)
  intro x hx
  have b := spectrum.norm_le_norm_of_mem hx
  exact (Real.norm_exp_sub_one_sub_id_le (b.trans hn)).trans (by gcongr)

omit [Nonempty ι] in
private lemma sqrt_error {S : M} (hs : 0 ≤ S) (hn : ‖S - 1‖ ≤ 1 / 2) :
    ‖CFC.sqrt S - 1‖ ≤ ‖S - 1‖ := by
  have h := IsSelfAdjoint.of_nonneg hs
  have eq : cfc (fun x : ℝ => Real.sqrt x - 1) S = CFC.sqrt S - 1 := by
    rw [cfc_sub Real.sqrt (fun _ => 1), cfc_const_one ℝ S h, CFC.sqrt_eq_real_sqrt S hs,
      cfcₙ_eq_cfc]
  rw [← eq]
  apply norm_cfc_le (norm_nonneg _)
  intro x hx
  have b := spectrum_shift h hx
  have bx : 0 ≤ x := by linarith [(abs_le.mp (b.trans hn)).1]
  rw [Real.norm_eq_abs]
  apply le_trans _ b
  rw [← show (Real.sqrt x - 1) * (Real.sqrt x + 1) = x - 1 by
    nlinarith [Real.sq_sqrt bx], abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (by
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x + 1)]
    linarith [Real.sqrt_nonneg x])

omit [Nonempty ι] in
private lemma log_error {S : M} (hs : IsSelfAdjoint S) (hn : ‖S - 1‖ ≤ 1 / 2) :
    ‖CFC.log S - (S - 1)‖ ≤ 2 * ‖S - 1‖ ^ 2 := by
  have hx : ∀ x ∈ spectrum ℝ S, 1 / 2 ≤ x := fun x h => by
    linarith [(abs_le.mp ((spectrum_shift hs h).trans hn)).1]
  have hc : ContinuousOn Real.log (spectrum ℝ S) :=
    Real.continuousOn_log.mono fun x h => ne_of_gt (by linarith [hx x h])
  have eq : cfc (fun x : ℝ => Real.log x - (id x - 1)) S = CFC.log S - (S - 1) := by
    unfold CFC.log
    rw [cfc_sub Real.log (fun x => id x - 1) S hc, cfc_sub id (fun _ => 1),
      cfc_id ℝ S hs, cfc_const_one ℝ S hs]
  rw [← eq]
  apply norm_cfc_le (by positivity)
  intro x h
  have hp : 0 < x := by linarith [hx x h]
  have hb : (x-1)^2 ≤ ‖S-1‖^2 := by
    rw [← sq_abs]; have := spectrum_shift hs h; gcongr
  have hinv := Real.one_sub_inv_le_log_of_pos hp
  have bound : x - 1 - Real.log x ≤ (x-1)^2 / x := by
    rw [le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hinv hp.le, inv_mul_cancel₀ hp.ne']
  rw [Real.norm_eq_abs, id_eq, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hp))]
  have h2 : (x-1)^2 / x ≤ 2 * ‖S-1‖^2 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right (hx x h) (sq_nonneg ‖S-1‖)]
  linarith

private lemma half_bounds {A : M} (ha : A.IsHermitian) (ba : ‖A‖ ≤ 16)
    {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1 / 1000000) :
    ‖exp ((x / 2) • A) - 1 - (x / 2) • A‖ ≤ 64 * x ^ 2 ∧
    ‖exp ((x / 2) • A) - 1‖ ≤ 16 * x ∧ ‖exp ((x / 2) • A)‖ ≤ 2 := by
  have b : ‖(x / 2) • A‖ ≤ 8 * x := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ x/2)]
    nlinarith
  have h := exp_error ((IsSelfAdjoint.all (x/2)).smul ha.isSelfAdjoint)
    (by linarith)
  have he : ‖exp ((x / 2) • A) - 1 - (x / 2) • A‖ ≤ 64 * x ^ 2 := by
    nlinarith [sq_le_sq₀ (norm_nonneg ((x/2) • A)) (by positivity : 0 ≤ 8*x) |>.mpr b]
  have hd : ‖exp ((x / 2) • A) - 1‖ ≤ 16 * x := by
    linarith [norm_le_norm_sub_add (exp ((x / 2) • A) - 1) ((x / 2) • A),
      mul_le_mul_of_nonneg_left hs hx]
  exact ⟨he, hd, by
    have := norm_le_norm_sub_add (exp ((x / 2) • A)) 1
    rw [norm_one] at this
    linarith⟩

omit [Nonempty ι] in
private lemma product_error {P Q X Y : M} {r e : ℝ}
    (hp : ‖P - 1‖ ≤ r) (hq : ‖Q - 1‖ ≤ r)
    (hx : ‖P - 1 - X‖ ≤ e) (hy : ‖Q - 1 - Y‖ ≤ e) :
    ‖P * Q - 1 - (X + Y)‖ ≤ r ^ 2 + (e + e) := by
  rw [show P * Q - 1 - (X + Y) =
    (P - 1) * (Q - 1) + ((P - 1 - X) + (Q - 1 - Y)) by noncomm_ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add hx hy)))
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp))

variable {A B : Matrix ι ι ℂ} {x : ℝ}

private lemma product_bounds (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 ≤ x) (hs : x ≤ 1 / 1000000) :
    ‖splitProduct A B x - 1 - (x/2) • (A + B)‖ ≤ 384*x^2 ∧
    ‖splitProduct A B x - 1‖ ≤ 17*x := by
  obtain ⟨ea, da, _⟩ := half_bounds ha ba hx hs
  obtain ⟨eb, db, _⟩ := half_bounds hb bb hx hs
  have h := product_error da db ea eb
  rw [← smul_add] at h
  have e : ‖splitProduct A B x - 1 - (x/2) • (A+B)‖ ≤ 384*x^2 := by
    unfold splitProduct
    linarith
  have l : ‖(x/2) • (A+B)‖ ≤ 16*x := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ x/2)]
    nlinarith [mul_le_mul_of_nonneg_left ((norm_add_le A B).trans (add_le_add ba bb)) hx]
  exact ⟨e, by linarith [norm_le_norm_sub_add (splitProduct A B x - 1) ((x/2) • (A+B)),
    mul_le_mul_of_nonneg_left hs hx]⟩

private lemma gram_bounds (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 ≤ x) (hs : x ≤ 1 / 1000000) :
    ‖splitPositive A B x - 1 - x • (A + B)‖ ≤ 1057*x^2 ∧
    ‖splitPositive A B x - 1‖ ≤ 35*x := by
  obtain ⟨e, d⟩ := product_bounds ha hb ba bb hx hs
  have ds := d
  have es := e
  rw [← norm_star, star_sub, star_one] at ds
  rw [← norm_star, star_sub, star_sub, star_one,
    ((IsSelfAdjoint.all (x/2)).smul (ha.isSelfAdjoint.add hb.isSelfAdjoint)).star_eq] at es
  have h := product_error d ds e es
  rw [← add_smul, add_halves] at h
  have err : ‖splitPositive A B x - 1 - x • (A+B)‖ ≤ 1057*x^2 := by
    unfold splitPositive
    linarith
  have l : ‖x • (A+B)‖ ≤ 32*x := by
    rw [norm_smul, Real.norm_of_nonneg hx]
    nlinarith [mul_le_mul_of_nonneg_left ((norm_add_le A B).trans (add_le_add ba bb)) hx]
  exact ⟨err, by linarith [norm_le_norm_sub_add (splitPositive A B x - 1) (x • (A+B)),
    mul_le_mul_of_nonneg_left hs hx]⟩

omit [Nonempty ι] in
private lemma half_deriv (A : M) (x : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((u / 2) • A))
      (exp ((x/2) • A) * ((1/2 : ℝ) • A)) x := by
  simpa only [smul_smul, ← div_eq_mul_one_div] using
    hasDerivAt_exp_smul_const ((1/2 : ℝ) • A) x

private lemma product_deriv (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 ≤ x) (hs : x ≤ 1 / 1000000) :
    ‖deriv (splitProduct A B) x‖ ≤ 64 := by
  have bA := (half_bounds ha ba hx hs).2.2
  have bB := (half_bounds hb bb hx hs).2.2
  have h : deriv (splitProduct A B) x = _ :=
    ((half_deriv A x).mul (half_deriv B x)).deriv
  rw [h]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) ?_
  grw [norm_mul_le, norm_mul_le, bA, bB]
  rw [norm_smul, norm_smul]
  grw [ba, bb]
  norm_num

private lemma unit_norm {U : M} (hu : U ∈ unitaryGroup ι ℂ) : ‖U‖ = 1 :=
  CStarRing.norm_coe_unitary (⟨U, hu⟩ : unitary M)

omit [Nonempty ι] in
private lemma polar_factor {D : M} (h : IsUnit D) :
    CFC.sqrt (D * star D) * polar D = D := by
  have hp := (IsStrictlyPositive.sqrt _ (posDef_mul_star h).isStrictlyPositive).isUnit
  rw [polar, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp), one_mul]

/-- Differentiate the self-adjoint product D U† and the identity U U† = 1.
The skew part bounds the derivative of U by ‖D′‖ + ‖D - U‖ ‖U′‖.
The last term can be absorbed because the positive polar factor is close to 1. -/
private lemma unitary_deriv (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 ≤ x) (hs : x ≤ 1 / 1000000) :
    ‖deriv (splitUnitary A B) x‖ ≤ 128 := by
  let D := splitProduct A B
  let U := splitUnitary A B
  have hu : ∀ t, U t ∈ unitaryGroup ι ℂ := splitUnitary_mem A B
  have hh : ∀ t, D t * star (U t) = CFC.sqrt (splitPositive A B t) := by
    intro t
    have hf : CFC.sqrt (splitPositive A B t) * U t = D t :=
      polar_factor (splitProduct_isUnit A B t)
    calc
      _ = CFC.sqrt (splitPositive A B t) * U t * star (U t) := by rw [hf]
      _ = _ := by rw [mul_assoc, mem_unitaryGroup_iff.mp (hu t), mul_one]
  have small : ‖D x - U x‖ ≤ 1 / 2 := by
    have hbnd : ‖splitPositive A B x - 1‖ ≤ 1 / 2 := by
      linarith [(gram_bounds ha hb ba bb hx hs).2]
    have hf : CFC.sqrt (splitPositive A B x) * U x = D x :=
      polar_factor (splitProduct_isUnit A B x)
    rw [← hf, ← sub_one_mul]
    apply (norm_mul_le _ _).trans
    rw [unit_norm (hu x), mul_one]
    exact (sqrt_error (splitPositive_posDef A B x).isStrictlyPositive.nonneg hbnd).trans hbnd
  have hd := ((contDiff_splitProduct A B).differentiable (by simp) x).hasDerivAt
  have hv := ((contDiff_splitUnitary A B).differentiable (by simp) x).hasDerivAt
  have hd' : HasDerivAt D (deriv D x) x := hd
  have hv' : HasDerivAt U (deriv U x) x := hv
  have h1 : U * (fun t => star (U t)) = fun _ => 1 := by
    funext t; exact mem_unitaryGroup_iff.mp (hu t)
  have h2 : D * (fun t => star (U t)) = U * (fun t => star (D t)) := by
    funext t
    change D t * star (U t) = U t * star (D t)
    have sa := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (splitPositive A B t))).star_eq
    rw [← hh t, star_mul, star_star] at sa
    exact sa.symm
  have hvv := hv'.mul hv'.star
  rw [h1] at hvv
  have hz := hvv.unique (hasDerivAt_const x (1 : M))
  have hdv := hd'.mul hv'.star
  rw [h2] at hdv
  have heq := hdv.unique (hv'.mul hd'.star)
  let W := deriv D x * star (U x) + (D x - U x) * star (deriv U x)
  have skewPart : (2 : ℝ) • (deriv U x * star (U x)) = W - star W := by
    unfold W
    rw [two_smul, star_add, star_mul, star_mul, star_star, star_star, star_sub, sub_mul, mul_sub]
    have hz' : U x * star (deriv U x) = -(deriv U x * star (U x)) :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
    rw [hz']
    rw [show deriv D x * star (U x) = deriv U x * star (D x) +
        U x * star (deriv D x) - D x * star (deriv U x) from eq_sub_of_add_eq heq]
    abel
  have ht := congrArg norm skewPart
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show ‖deriv U x * star (U x)‖ = ‖deriv U x‖ from
      CStarRing.norm_mul_coe_unitary _ (star (⟨U x, hu x⟩ : unitary M))] at ht
  have hw : ‖W‖ ≤ 64 + 1 / 2 * ‖deriv U x‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · apply (norm_mul_le _ _).trans
      rw [norm_star, unit_norm (hu x), mul_one]
      exact product_deriv ha hb ba bb hx hs
    · apply (norm_mul_le _ _).trans
      rw [norm_star]
      gcongr
  have sub := norm_sub_le W (star W)
  rw [norm_star] at sub
  change ‖deriv U x‖ ≤ 128
  linarith

private lemma transport_bound (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 ≤ x) (hs : x ≤ 1 / 1000000) :
    ‖splitTransport A B x hx - 1‖ ≤ 64 * x := by
  have h := transport_solves (contDiff_splitUnitary A B) (splitUnitary_mem A B) hx
  have b := norm_image_sub_le_of_norm_deriv_le_segment' (C := 64) h.2
  suffices ∀ u ∈ Ico 0 x, ‖generator (splitUnitary A B) u *
      transport (splitUnitary A B) (contDiff_splitUnitary A B) (splitUnitary_mem A B) hx u‖ ≤ 64 by
    simpa only [h.1, sub_zero, splitTransport] using b this x ⟨hx, le_rfl⟩
  intro u hu
  apply (norm_mul_le _ _).trans
  rw [unit_norm (transport_unitary _ _ hx u ⟨hu.1, hu.2.le⟩), mul_one, generator, norm_smul]
  grw [norm_mul_le]
  rw [norm_star, unit_norm (splitUnitary_mem A B u), mul_one,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith [unitary_deriv ha hb ba bb hu.1 (hu.2.le.trans hs)]

private lemma log_bound (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 < x) (hs : x ≤ 1 / 1000000) :
    ‖x⁻¹ • CFC.log (splitPositive A B x) - (A + B)‖ ≤ 3507 * x := by
  have ⟨e, d⟩ := gram_bounds ha hb ba bb hx.le hs
  have h := log_error (splitPositive_posDef A B x).isHermitian.isSelfAdjoint (by linarith)
  have sqb : ‖splitPositive A B x - 1‖^2 ≤ (35*x)^2 := by gcongr
  rw [← inv_smul_smul₀ hx.ne' (A+B), ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_le_iff₀ hx]
  linarith [norm_sub_le_norm_sub_add_norm_sub (CFC.log (splitPositive A B x))
    (splitPositive A B x - 1) (x • (A+B))]

/-- A uniform estimate for both signed and rescaled Hermitian layers. -/
theorem approximation (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 < x) (hs : x ≤ 1 / 1000000) :
    ‖transportedLog A B x hx.le - (A+B)‖ < 1/2 := by
  let V := splitTransport A B x hx.le
  let H := x⁻¹ • CFC.log (splitPositive A B x)
  let C := A+B
  have nv : ‖V‖ = 1 := unit_norm (splitTransport_mem A B x hx.le)
  have nc : ‖C‖ ≤ 32 := by unfold C; linarith [norm_add_le A B]
  have dv : ‖V - 1‖ ≤ 64*x := transport_bound ha hb ba bb hx.le hs
  have er : ‖H - C‖ ≤ 3507*x := log_bound ha hb ba bb hx hs
  have dec : transportedLog A B x hx.le - (A+B) =
      star V * (H-C) * V + ((star V - 1) * C * V + C * (V-1)) := by
    change x⁻¹ • (star V * CFC.log (splitPositive A B x) * V) - C = _
    unfold H
    rw [← smul_mul_assoc, ← mul_smul_comm]
    noncomm_ring
  have dv' : ‖star V - 1‖ ≤ 64*x := by
    simpa only [star_sub, star_one] using (norm_star (V-1)).le.trans dv
  rw [dec]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))) ?_
  grw [norm_mul_le, norm_mul_le, norm_mul_le, norm_mul_le, norm_mul_le, norm_star,
    nv, er, nc, dv, dv']
  linarith

omit [Nonempty ι] in
private lemma entry_norm (X : M) (i j : ι) : ‖X i j‖ ≤ ‖X‖ := by
  let v : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
  have b := X.l2_opNorm_mulVec v
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm (X *ᵥ v)) i).trans b
  simpa [v, Matrix.mulVec, dotProduct, PiLp.single_apply] using h

/-- A single real entry inherits the strict operator norm estimate. -/
theorem entry_bound (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ba : ‖A‖ ≤ 16) (bb : ‖B‖ ≤ 16) (hx : 0 < x) (hs : x ≤ 1 / 1000000) (i j : ι) :
    |(transportedLog A B x hx.le i j).re - ((A+B) i j).re| < 1/2 := by
  have h := (entry_norm _ i j).trans_lt (approximation ha hb ba bb hx hs)
  rw [Matrix.sub_apply] at h
  exact (Complex.abs_re_le_norm _).trans_lt h

open Blockade
variable {L : ℕ}

/-- A compressed flip is Hermitian and satisfies X³ = X, so its norm is at most one. -/
theorem flip_norm (j : Fin L) : ‖Blockade.flip .periodic j‖ ≤ 1 := by
  let X := Blockade.flip .periodic j
  have cubic : X * X * X = X := flip_cubic j
  have h : star X = X := flip_hermitian j
  have square : ‖X * X‖ = ‖X‖ * ‖X‖ := by
    simpa only [h] using CStarRing.norm_star_mul_self (x := X)
  have proj := CStarRing.norm_star_mul_self (x := X * X)
  rw [star_mul, h, ← mul_assoc, cubic] at proj
  change ‖X‖ ≤ 1
  have bound : ‖X * X‖ ≤ 1 := by nlinarith
  nlinarith

theorem layer_norm (L : ℕ) (even : Bool) : ‖layer L even‖ ≤ (L : ℝ) := by
  unfold layer
  refine (norm_sum_le _ _).trans ?_
  have aux : ∀ j : Fin L, ‖if decide (Even j.val) = even then Blockade.flip .periodic j else 0‖ ≤ 1 := by
    intro j
    split
    · exact flip_norm j
    · simp
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => aux j))

theorem even_norm (L : ℕ) : ‖evenFlips L‖ ≤ (L : ℝ) := by
  rw [← layer_even]; exact layer_norm _ _

theorem odd_norm (L : ℕ) : ‖oddFlips L‖ ≤ (L : ℝ) := by
  rw [← layer_odd]; exact layer_norm _ _

theorem even_hermitian (L : ℕ) : (evenFlips L).IsHermitian := by
  rw [← layer_even]; exact layer_hermitian _ _

theorem odd_hermitian (L : ℕ) : (oddFlips L).IsHermitian := by
  rw [← layer_odd]; exact layer_hermitian _ _

end
end Lean4QIntegrability.AlternatingPXP.SmallStep
