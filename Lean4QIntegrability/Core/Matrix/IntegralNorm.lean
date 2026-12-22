module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Operator norm of a matrix integral with a pointwise factorization -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set MeasureTheory InnerProductSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℝ}

local notation "T" => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)

/-- Pairing a matrix with two fixed vectors as a real continuous linear functional. -/
private noncomputable def coefficient (x y : EuclideanSpace ℂ ι) : Matrix ι ι ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (⟪T M x, y⟫_ℂ).re
      map_add' := by intro A B; simp [inner_add_left]
      map_smul' := by
        intro c A
        simp only [RingHom.id_apply, ← Complex.coe_smul, map_smul,
          _root_.smul_apply, inner_smul_left, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul] }

private theorem coefficient_one (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) :
    coefficient x x 1 = 1 := by
  change RCLike.re ⟪T 1 x, x⟫_ℂ = 1
  rw [map_one, one_apply_eq_self, ← norm_sq_eq_re_inner, hx, one_pow]

private theorem coefficient_sq (D : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    coefficient x x (star D * D) = ‖T D x‖ ^ 2 := by
  change RCLike.re ⟪T (star D * D) x, x⟫_ℂ = _
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem coefficient_bound (A B Z : Matrix ι ι ℂ) (hK : 0 ≤ K) (hz : ‖Z‖ ≤ K)
    (x y : EuclideanSpace ℂ ι) :
    coefficient x y (A * Z * B) ≤
      K / 2 * (coefficient y y (A * star A) + coefficient x x (star B * B)) := by
  have qa : coefficient y y (A * star A) = ‖T (star A) y‖ ^ 2 := by
    simpa only [star_star] using coefficient_sq (star A) y
  rw [qa, coefficient_sq]
  change (⟪T (A * Z * B) x, y⟫_ℂ).re ≤ _
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star]
  have bound : ‖T Z (T B x)‖ ≤ K * ‖T B x‖ :=
    (T Z).le_of_opNorm_le (by rwa [l2_opNorm_toEuclideanCLM]) _
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans ?_))
  nlinarith only [mul_nonneg hK (sq_nonneg (‖T (star A) y‖ - ‖T B x‖))]

/-- The two integrated Gram matrices are scalar. Only existence of the middle
factor is required at each point. No continuity or measurability of a choice
of these factors is used. -/
public theorem norm_integral_le_of_factor {A B F : ℝ → Matrix ι ι ℂ} {c K : ℝ}
    (ha : ContinuousOn A (Icc 0 1)) (hb : ContinuousOn B (Icc 0 1))
    (hf : ContinuousOn F (Icc 0 1)) (hc : 0 ≤ c) (hk : 0 ≤ K)
    (hA : (∫ t in Icc (0 : ℝ) 1, A t * star (A t)) = c • (1 : Matrix ι ι ℂ))
    (hB : (∫ t in Icc (0 : ℝ) 1, star (B t) * B t) = c • (1 : Matrix ι ι ℂ))
    (fact : ∀ t ∈ Icc (0 : ℝ) 1, ∃ Z : Matrix ι ι ℂ, ‖Z‖ ≤ K ∧ F t = A t * Z * B t) :
    ‖∫ t in Icc (0 : ℝ) 1, F t‖ ≤ c * K := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg hc hk) fun x y hx hy => ?_
  have a : IntegrableOn (fun t => A t * star (A t)) (Icc (0 : ℝ) 1) :=
    (ha.mul ha.star).integrableOn_Icc
  have b : IntegrableOn (fun t => star (B t) * B t) (Icc (0 : ℝ) 1) :=
    (hb.star.mul hb).integrableOn_Icc
  have f : IntegrableOn F (Icc (0 : ℝ) 1) := hf.integrableOn_Icc
  have ay := (coefficient y y).integrable_comp a
  have bx := (coefficient x x).integrable_comp b
  change coefficient x y (∫ t in Icc (0 : ℝ) 1, F t) ≤ _
  rw [← (coefficient x y).integral_comp_comm f]
  refine (setIntegral_mono_on ((coefficient x y).integrable_comp f)
    ((ay.add bx).const_mul (K / 2)) measurableSet_Icc ?_).trans ?_
  · intro t ht
    obtain ⟨Z, hz, e⟩ := fact t ht
    rw [e]
    exact coefficient_bound _ _ _ hk hz x y
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add ay bx, (coefficient y y).integral_comp_comm a,
      (coefficient x x).integral_comp_comm b, hA, hB, map_smul, map_smul,
      coefficient_one x hx, coefficient_one y hy, smul_eq_mul]
    exact le_of_eq (by ring)

end Lean4QIntegrability.MatrixPath
