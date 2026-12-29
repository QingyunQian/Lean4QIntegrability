module

public import Lean4QIntegrability.Models.AlternatingPXP.Intertwining
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Adapted for this model from Yupeng Wang's archived matrix development at
795e9a42bcca5735cbd668b388fd53034b89e7e6, Lean4QIntegrability/Core/Matrix/Transport.lean. -/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.MatrixPath

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff

private theorem deriv_matrix_mul {m n p : Type*} [Finite m] [Fintype n] [Finite p]
    {u : ℝ → Matrix m n ℂ} {v : ℝ → Matrix n p ℂ}
    {u' : Matrix m n ℂ} {v' : Matrix n p ℂ} {x : ℝ} {s : Set ℝ}
    (hu : HasDerivWithinAt u u' s x) (hv : HasDerivWithinAt v v' s x) :
    HasDerivWithinAt (fun t => u t * v t) (u x * v' + u' * v x) s x := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite p
  let M : Matrix m n ℂ →L[ℝ] Matrix n p ℂ →L[ℝ] Matrix m p ℂ :=
    (mulLinearMap ℝ).mkContinuous₂ 1 (by
      intro A B
      rw [one_mul]
      exact l2_opNorm_mul A B)
  exact M.hasDerivWithinAt_of_bilinear hu hv

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {U : ℝ → Matrix ι ι ℂ} {W : ℝ → Matrix κ κ ℂ} {J : Matrix ι κ ℂ}
  {a b : ℝ}

theorem intertwine_unitary_star {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hp : P ∈ unitaryGroup ι ℂ) (hq : Q ∈ unitaryGroup κ ℂ) (h : P * J = J * Q) :
    star P * J = J * star Q := by
  calc
    _ = star P * (J * Q) * star Q := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mem_unitaryGroup_iff.mp hq,
        Matrix.mul_one]
    _ = _ := by
      rw [← h, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hp, Matrix.one_mul]

theorem intertwine_generator (hd : ContDiff ℝ ∞ U) (he : ContDiff ℝ ∞ W)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (hw : ∀ t, W t ∈ unitaryGroup κ ℂ)
    (h : ∀ t, U t * J = J * W t) (t : ℝ) :
    generator U t * J = J * generator W t := by
  have hj := (hasDerivAt_const t J).hasDerivWithinAt (s := Set.univ)
  have d := deriv_matrix_mul
    ((hd.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := Set.univ)) hj
  have e := deriv_matrix_mul hj
    ((he.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := Set.univ))
  simp only [hasDerivWithinAt_univ, h, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at d e
  have dv := d.unique e
  unfold generator
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    intertwine_unitary_star (hu t) (hw t) (h t), ← Matrix.mul_assoc, dv, Matrix.mul_assoc]

/-- Intertwining the unitary paths intertwines their transports. Differentiate
V₁† J V₂, so no assumption on the rank of the rectangular matrix J is needed. -/
theorem intertwine_transport (hd : ContDiff ℝ ∞ U) (he : ContDiff ℝ ∞ W)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (hw : ∀ t, W t ∈ unitaryGroup κ ℂ)
    (h : ∀ t, U t * J = J * W t) (hab : a ≤ b) (t : ℝ) (ht : t ∈ Icc a b) :
    transport U hd hu hab t * J = J * transport W he hw hab t := by
  let P := transport U hd hu hab
  let Q := transport W he hw hab
  have hp : Solves (generator U) a b 1 P := transport_solves hd hu hab
  have hq : Solves (generator W) a b 1 Q := transport_solves he hw hab
  let Y := fun x => star (P x) * J * Q x
  have dy : ∀ x ∈ Icc a b, HasDerivWithinAt Y 0 (Icc a b) x := by
    intro x hx
    have d := deriv_matrix_mul (deriv_matrix_mul (hp.2 x hx).star
      ((hasDerivAt_const x J).hasDerivWithinAt (s := Icc a b))) (hq.2 x hx)
    have hm := intertwine_generator hd he hu hw h x
    simp only [Matrix.mul_zero, zero_add, star_mul, generator_skew hd hu x, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc] at d
    have hm' : star (P x) * generator U x * J = star (P x) * J * generator W x := by
      rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc]
    rw [hm', add_neg_cancel] at d
    exact d
  have heq : star (P t) * J * Q t = J := by
    have hc : ContinuousOn Y (Icc a b) := fun x hx => (dy x hx).continuousWithinAt
    have hd' : ∀ x ∈ Ico a b, HasDerivWithinAt Y 0 (Ici x) x :=
      fun x hx => (dy x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)
    simpa only [Y, hp.1, hq.1, star_one, Matrix.one_mul, Matrix.mul_one] using
      constant_of_has_deriv_right_zero hc hd' t ht
  have hp' : P t * star (P t) = 1 := mem_unitaryGroup_iff.mp (transport_unitary hd hu hab t ht)
  change P t * J = J * Q t
  calc
    _ = P t * (star (P t) * J * Q t) := by rw [heq]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp', Matrix.one_mul]

end Lean4QIntegrability.AlternatingPXP.MatrixPath
