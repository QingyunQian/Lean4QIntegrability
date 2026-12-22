module

public import Lean4QIntegrability.Core.Matrix.ResolventFactor
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted bounds for positive affine resolvents

A relative perturbation of norm at most one half bounds both endpoint
weights uniformly, without a bound on the condition number. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A W : Matrix ι ι ℂ} {u : ℝ}

/-- Inverse of the segment joining the identity and `A`, used for `logSlope`. -/
def affineResolvent (A : Matrix ι ι ℂ) (u : ℝ) : Matrix ι ι ℂ :=
  ((1 - u) • (1 : Matrix ι ι ℂ) + u • A)⁻¹

omit [Fintype ι] in
private theorem segment_posDef (hA : A.PosDef) (hu : u ∈ Icc (0 : ℝ) 1) :
    ((1 - u) • (1 : Matrix ι ι ℂ) + u • A).PosDef := by
  rcases hu.2.eq_or_lt with he | lt
  · simpa [he] using hA
  exact (Matrix.PosDef.one.smul (sub_pos.mpr lt)).add_posSemidef
    (hA.posSemidef.smul hu.1)

/-- The inverse is continuous up to each endpoint of the positive segment. -/
theorem affineResolvent_continuousOn (hA : A.PosDef) :
    ContinuousOn (affineResolvent A) (Icc (0 : ℝ) 1) := by
  let M (u : ℝ) := (1 - u) • (1 : Matrix ι ι ℂ) + u • A
  have eq : affineResolvent A = Ring.inverse ∘ M :=
    funext fun u => Matrix.nonsing_inv_eq_ringInverse _
  rw [eq]
  intro u hu
  have unit : IsUnit (M u) := (segment_posDef hA hu).isStrictlyPositive.isUnit
  have inv : ContinuousAt Ring.inverse (M u) := NormedRing.inverse_continuousAt unit.unit
  exact (inv.comp (show ContinuousAt M u by unfold M; fun_prop)).continuousWithinAt

private theorem inv_mul {M : Matrix ι ι ℂ} (h : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp h)

private theorem mul_inv {M : Matrix ι ι ℂ} (h : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h)

private theorem sqrt_cancel {M : Matrix ι ι ℂ} (hM : M.PosDef) (B : Matrix ι ι ℂ) :
    CFC.sqrt M * ((CFC.sqrt M)⁻¹ * B * (CFC.sqrt M)⁻¹) * CFC.sqrt M = B := by
  have q := (IsStrictlyPositive.sqrt M hM.isStrictlyPositive).isUnit
  rw [← mul_assoc, ← mul_assoc, mul_inv q, one_mul, mul_assoc, inv_mul q, mul_one]

private theorem sqrt_contraction {M X : Matrix ι ι ℂ} {r : ℝ} (hM : M.PosDef)
    (hr : 0 ≤ r) (le : r • (X * star X) ≤ M) :
    r * ‖(CFC.sqrt M)⁻¹ * X‖ ^ 2 ≤ 1 := by
  let Q := CFC.sqrt M
  have q : IsUnit Q := (IsStrictlyPositive.sqrt M hM.isStrictlyPositive).isUnit
  have hd : IsSelfAdjoint Q⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.inv.isSelfAdjoint
  have eq : Q⁻¹ * M * Q⁻¹ = 1 := by
    have sq : Q * Q = M := CFC.sqrt_mul_sqrt_self M hM.isStrictlyPositive.nonneg
    rw [← sq, ← mul_assoc, inv_mul q, one_mul, mul_inv q]
  have bound : r • ((Q⁻¹ * X) * star (Q⁻¹ * X)) ≤ 1 := by
    rw [star_mul, hd.star_eq, ← eq]
    simpa only [mul_smul_comm, smul_mul_assoc, mul_assoc] using hd.conjugate_le_conjugate le
  have contract := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (smul_nonneg hr (mul_star_self_nonneg _))).mpr bound
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, CStarRing.norm_self_mul_star, ← sq] at contract
  exact contract

private theorem norm_factor_le {X Z : Matrix ι ι ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hx : r * ‖X‖ ^ 2 ≤ 1) :
    r * ‖X * Z * star X‖ ≤ ‖Z‖ := by
  calc
    _ ≤ r * (‖X‖ * ‖Z‖ * ‖star X‖) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) hr
    _ = (r * ‖X‖ ^ 2) * ‖Z‖ := by rw [norm_star]; ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg Z)

/-- Moving along the positive segment preserves the relative perturbation bound. -/
private theorem segment_relative (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    let M := (1 - u) • (1 : Matrix ι ι ℂ) + u • A
    ‖(CFC.sqrt M)⁻¹ * (W * M * W⁻¹ - M) * (CFC.sqrt M)⁻¹‖ ≤ 1 / 2 := by
  intro M
  have hM : M.PosDef := segment_posDef hA hu
  let D := (CFC.sqrt M)⁻¹
  let P := CFC.sqrt A
  let J := P⁻¹ * (W * A * W⁻¹ - A) * P⁻¹
  have hd : IsSelfAdjoint D :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.inv.isSelfAdjoint
  have hp : IsSelfAdjoint P :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSelfAdjoint
  have hc : u * ‖D * P‖ ^ 2 ≤ 1 := by
    apply sqrt_contraction hM hu.1
    rw [hp.star_eq, show P * P = A from CFC.sqrt_mul_sqrt_self A hA.isStrictlyPositive.nonneg]
    exact le_add_of_nonneg_left (smul_nonneg (sub_nonneg.mpr hu.2) zero_le_one)
  have shift : W * M * W⁻¹ - M = u • (W * A * W⁻¹ - A) := by
    simp only [M, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_inv hW,
      add_sub_add_left_eq_sub, smul_sub]
  have eq : D * (W * M * W⁻¹ - M) * D = u • (D * P * J * star (D * P)) := by
    have decomp : P * J * P = W * A * W⁻¹ - A := sqrt_cancel hA _
    rw [shift, ← decomp, star_mul, hp.star_eq, hd.star_eq]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  change ‖D * _ * D‖ ≤ _
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
  exact (norm_factor_le hu.1 hc).trans small

private theorem perturbed_inv_bound {M : Matrix ι ι ℂ} {r : ℝ} (hM : M.PosDef)
    (hr : 0 ≤ r) (lo : r • (1 : Matrix ι ι ℂ) ≤ M) (hW : IsUnit W)
    (small : ‖(CFC.sqrt M)⁻¹ * (W * M * W⁻¹ - M) * (CFC.sqrt M)⁻¹‖ ≤ 1 / 2) :
    r * ‖W * M⁻¹ * W⁻¹‖ ≤ 2 := by
  let P := CFC.sqrt M
  let J := P⁻¹ * (W * M * W⁻¹ - M) * P⁻¹
  have p : IsUnit P := (IsStrictlyPositive.sqrt M hM.isStrictlyPositive).isUnit
  have hd : IsSelfAdjoint P⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.inv.isSelfAdjoint
  have q := hM.isStrictlyPositive.isUnit
  have gb : W * M * W⁻¹ * (W * M⁻¹ * W⁻¹) = 1 := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ W⁻¹ W, inv_mul hW, mul_one,
      mul_assoc W M M⁻¹, mul_inv q, mul_one, mul_inv hW]
  have shift : W * M * W⁻¹ - M = (1 : ℝ) • (P * J * P) := by
    rw [one_smul]; exact (sqrt_cancel hM _).symm
  have rel : M⁻¹ * P = P⁻¹ := by
    have sq : P * P = M := CFC.sqrt_mul_sqrt_self M hM.isStrictlyPositive.nonneg
    rw [← sq, Matrix.mul_inv_rev, mul_assoc, inv_mul p, mul_one]
  have contract : ‖(1 : ℝ) • (P * M⁻¹ * P)‖ ≤ 1 := by
    rw [one_smul, mul_assoc, rel, mul_inv p]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ zero_le_one).mpr le_rfl
  obtain ⟨Z, hz, factor⟩ := exists_resolvent_right_factor (inv_mul q) gb shift small contract
  have eq : W * M⁻¹ * W⁻¹ = P⁻¹ * Z * star P⁻¹ := by
    rw [rel] at factor
    rw [hd.star_eq, ← factor, mul_assoc _ P P⁻¹, mul_inv p, mul_one]
  have hc : r * ‖P⁻¹‖ ^ 2 ≤ 1 := by
    simpa only [mul_one] using sqrt_contraction (X := 1) hM hr
      (by simpa only [star_one, one_mul] using lo)
  rw [eq]
  exact (norm_factor_le hr hc).trans hz

/-- The weighted resolvent and its product with `A` stay bounded after
scaling by the two segment coordinates, including at both endpoints. -/
theorem weighted_resolvent_bounds (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * ‖W * affineResolvent A u * W⁻¹‖ ≤ 2 ∧
      u * ‖W * affineResolvent A u * A * W⁻¹‖ ≤ 3 := by
  let R := affineResolvent A u
  have hM := segment_posDef hA hu
  have h₁ : (1 - u) * ‖W * R * W⁻¹‖ ≤ 2 :=
    perturbed_inv_bound hM (sub_nonneg.mpr hu.2)
      (le_add_of_nonneg_right (smul_nonneg hu.1 hA.isStrictlyPositive.nonneg)) hW
      (segment_relative hA hW small hu)
  refine ⟨h₁, ?_⟩
  have id : W * R * ((1 - u) • (1 : Matrix ι ι ℂ) + u • A) * W⁻¹ = 1 := by
    rw [mul_assoc W R, show R * _ = 1 from inv_mul hM.isStrictlyPositive.isUnit,
      mul_one, mul_inv hW]
  have eq : u • (W * R * A * W⁻¹) = 1 - (1 - u) • (W * R * W⁻¹) := by
    rw [eq_sub_iff_add_eq, add_comm]
    simpa only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one] using id
  have one : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ zero_le_one).mpr le_rfl
  calc
    _ = ‖u • (W * R * A * W⁻¹)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖(1 - u) • (W * R * W⁻¹)‖ := by
      rw [eq]; exact norm_sub_le _ _
    _ ≤ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
      linarith

private theorem resolvent_split (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ S T : Matrix ι ι ℂ, ‖S‖ ≤ 2 ∧ ‖T‖ ≤ 3 ∧
      W * affineResolvent A u = S * W + T * (W * A⁻¹) := by
  obtain ⟨b₁, b₂⟩ := weighted_resolvent_bounds hA hW small hu
  refine ⟨(1 - u) • (W * affineResolvent A u * W⁻¹),
    u • (W * affineResolvent A u * A * W⁻¹), ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact b₁
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact b₂
  rw [smul_mul_assoc, mul_assoc _ W⁻¹ W, inv_mul hW, mul_one, smul_mul_assoc,
    ← mul_assoc _ W A⁻¹, mul_assoc _ W⁻¹ W, inv_mul hW, mul_one, mul_assoc _ A A⁻¹,
    mul_inv hA.isStrictlyPositive.isUnit, mul_one, ← add_smul, sub_add_cancel, one_smul]

/-- A test matrix can be estimated by its two weighted endpoint values. -/
theorem weighted_resolvent_mul_le (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) (X : Matrix ι ι ℂ) :
    ‖W * affineResolvent A u * X‖ ≤ 2 * ‖W * X‖ + 3 * ‖W * A⁻¹ * X‖ := by
  obtain ⟨S, T, bs, bt, split⟩ := resolvent_split hA hW small hu
  rw [split, add_mul, mul_assoc S, mul_assoc T]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right bs (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right bt (norm_nonneg _))))

private theorem two_three_max (a b : ℝ) : 2 * a + 3 * b ≤ 5 * max a b := by
  linarith [le_max_left a b, le_max_right a b]

theorem weighted_resolvent_mul_max (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) (X : Matrix ι ι ℂ) :
    ‖W * affineResolvent A u * X‖ ≤ 5 * max ‖W * X‖ ‖W * A⁻¹ * X‖ :=
  (weighted_resolvent_mul_le hA hW small hu X).trans (two_three_max _ _)

/-- The endpoint estimate for a column, with its Euclidean norm. -/
theorem weighted_resolvent_apply_le (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) (x : ι → ℂ) :
    ‖WithLp.toLp 2 ((W * affineResolvent A u) *ᵥ x)‖ ≤
      2 * ‖WithLp.toLp 2 (W *ᵥ x)‖ + 3 * ‖WithLp.toLp 2 ((W * A⁻¹) *ᵥ x)‖ := by
  obtain ⟨S, T, bs, bt, split⟩ := resolvent_split hA hW small hu
  rw [split, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, WithLp.toLp_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((Matrix.l2_opNorm_mulVec S (WithLp.toLp 2 (W *ᵥ x))).trans
      (mul_le_mul_of_nonneg_right bs (norm_nonneg _)))
    ((Matrix.l2_opNorm_mulVec T (WithLp.toLp 2 ((W * A⁻¹) *ᵥ x))).trans
      (mul_le_mul_of_nonneg_right bt (norm_nonneg _))))

theorem weighted_resolvent_apply_max (hA : A.PosDef) (hW : IsUnit W)
    (small : ‖(CFC.sqrt A)⁻¹ * (W * A * W⁻¹ - A) * (CFC.sqrt A)⁻¹‖ ≤ 1 / 2)
    (hu : u ∈ Icc (0 : ℝ) 1) (x : ι → ℂ) :
    ‖WithLp.toLp 2 ((W * affineResolvent A u) *ᵥ x)‖ ≤
      5 * max ‖WithLp.toLp 2 (W *ᵥ x)‖ ‖WithLp.toLp 2 ((W * A⁻¹) *ᵥ x)‖ :=
  (weighted_resolvent_apply_le hA hW small hu x).trans (two_three_max _ _)

end
end Lean4QIntegrability.MatrixPath
