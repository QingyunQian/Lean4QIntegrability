module

public import Lean4QIntegrability.Models.AlternatingPXP.TransportedLog
public import Lean4QIntegrability.Models.AlternatingPXP.Transport

/-! Adapted for this model from Yupeng Wang's archived matrix development at
795e9a42bcca5735cbd668b388fd53034b89e7e6, Lean4QIntegrability/Core/Matrix/Symmetry.lean. -/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.MatrixPath

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B : Matrix ι ι ℂ} {C D : Matrix κ κ ℂ} {J : Matrix ι κ ℂ}

theorem star_splitProduct (ha : A.IsHermitian) (hb : B.IsHermitian) (x : ℝ) :
    star (splitProduct A B x) = splitProduct B A x := by
  have ha' : star A = A := ha
  have hb' : star B = B := hb
  simp only [splitProduct, star_mul, star_exp, star_smul, star_trivial, ha', hb']

private theorem exp_intertwines (ha : A.IsHermitian) (hc : C.IsHermitian)
    (h : A * J = J * C) (z : ℝ) : exp (z • A) * J = J * exp (z • C) := by
  apply intertwine_exp (ha.smul (IsSelfAdjoint.all z)) (hc.smul (IsSelfAdjoint.all z))
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

theorem intertwine_splitProduct (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (hac : A * J = J * C) (hbd : B * J = J * D)
    (x : ℝ) : splitProduct A B x * J = J * splitProduct C D x := by
  unfold splitProduct
  rw [Matrix.mul_assoc, exp_intertwines hb hd hbd, ← Matrix.mul_assoc,
    exp_intertwines ha hc hac, Matrix.mul_assoc]

theorem intertwine_splitPositive (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (hac : A * J = J * C) (hbd : B * J = J * D)
    (x : ℝ) : splitPositive A B x * J = J * splitPositive C D x := by
  unfold splitPositive
  rw [star_splitProduct ha hb, star_splitProduct hc hd, Matrix.mul_assoc,
    intertwine_splitProduct hb ha hd hc hbd hac, ← Matrix.mul_assoc,
    intertwine_splitProduct ha hb hc hd hac hbd, Matrix.mul_assoc]

theorem intertwine_splitTransport (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (hac : A * J = J * C) (hbd : B * J = J * D)
    (t : ℝ) (ht : 0 ≤ t) : splitTransport A B t ht * J = J * splitTransport C D t ht := by
  apply intertwine_transport (contDiff_splitUnitary A B) (contDiff_splitUnitary C D)
    (splitUnitary_mem A B) (splitUnitary_mem C D) _ ht t ⟨ht, le_rfl⟩
  intro x
  apply intertwine_polar (splitProduct_isUnit A B x) (splitProduct_isUnit C D x)
    (intertwine_splitProduct ha hb hc hd hac hbd x)
  rw [star_splitProduct ha hb, star_splitProduct hc hd]
  exact intertwine_splitProduct hb ha hd hc hbd hac x

/-- Any simultaneous intertwiner of the self-adjoint layers passes through the
entire construction. In particular, one can work on a common invariant subspace. -/
theorem intertwine_transportedLog (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (hac : A * J = J * C) (hbd : B * J = J * D)
    (t : ℝ) (ht : 0 ≤ t) : transportedLog A B t ht * J = J * transportedLog C D t ht := by
  have htj := intertwine_splitTransport ha hb hc hd hac hbd t ht
  have hsj := intertwine_unitary_star (splitTransport_mem A B t ht)
    (splitTransport_mem C D t ht) htj
  have hlj := intertwine_log (splitPositive_posDef A B t).isHermitian
    (splitPositive_posDef C D t).isHermitian (intertwine_splitPositive ha hb hc hd hac hbd t)
  dsimp only [transportedLog]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, htj, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (CFC.log _) J, hlj, ← Matrix.mul_assoc, hsj]
  simp only [Matrix.mul_assoc]

theorem splitProduct_neg (ha : A.IsHermitian) (hb : B.IsHermitian) (x : ℝ) :
    splitProduct (-A) (-B) x = (star (splitProduct A B x))⁻¹ := by
  rw [star_splitProduct ha hb, splitProduct, splitProduct, smul_neg, smul_neg,
    Matrix.exp_neg, Matrix.exp_neg, Matrix.mul_inv_rev]

theorem splitPositive_neg (ha : A.IsHermitian) (hb : B.IsHermitian) (x : ℝ) :
    splitPositive (-A) (-B) x = (splitPositive A B x)⁻¹ := by
  have h : star ((star (splitProduct A B x))⁻¹) = (splitProduct A B x)⁻¹ := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_nonsing_inv,
      conjTranspose_conjTranspose]
  unfold splitPositive
  rw [splitProduct_neg ha hb, h, Matrix.mul_inv_rev]

theorem splitUnitary_neg (ha : A.IsHermitian) (hb : B.IsHermitian) :
    splitUnitary (-A) (-B) = splitUnitary A B := by
  funext x
  let P := CFC.sqrt (splitPositive A B x)
  let F := splitProduct A B x
  have hp := splitPositive_posDef A B x
  have hu : IsUnit P.det := (isUnit_iff_isUnit_det P).mp
    (IsStrictlyPositive.sqrt _ hp.isStrictlyPositive).isUnit
  have hf : IsUnit (star F).det :=
    (isUnit_iff_isUnit_det _).mp (splitProduct_isUnit A B x).star
  have hsq : P * P = F * star F := CFC.sqrt_mul_sqrt_self _ hp.isStrictlyPositive.nonneg
  change (CFC.sqrt (splitPositive (-A) (-B) x))⁻¹ * splitProduct (-A) (-B) x = P⁻¹ * F
  rw [splitPositive_neg ha hb, ← hp.posSemidef.inv_sqrt, splitProduct_neg ha hb]
  change P⁻¹⁻¹ * (star F)⁻¹ = P⁻¹ * F
  rw [nonsing_inv_nonsing_inv _ hu]
  calc
    _ = P⁻¹ * (P * P) * (star F)⁻¹ := by rw [← mul_assoc, nonsing_inv_mul _ hu, one_mul]
    _ = _ := by rw [hsq, mul_assoc, mul_assoc F, mul_nonsing_inv _ hf, mul_one]

theorem splitTransport_neg (ha : A.IsHermitian) (hb : B.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) : splitTransport (-A) (-B) t ht = splitTransport A B t ht := by
  have h := transport_solves (contDiff_splitUnitary (-A) (-B)) (splitUnitary_mem (-A) (-B)) ht
  have hv := transport_solves (contDiff_splitUnitary A B) (splitUnitary_mem A B) ht
  have he := splitUnitary_neg ha hb
  have hgen := congrArg generator he
  rw [hgen] at h
  exact h.eqOn hv (continuous_generator (contDiff_splitUnitary A B)).continuousOn
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)

/-- Simultaneously negating both layers leaves the polar path fixed and inverts
its positive product. Thus the transported logarithm reverses sign. -/
theorem transportedLog_neg (ha : A.IsHermitian) (hb : B.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) : transportedLog (-A) (-B) t ht = -transportedLog A B t ht := by
  have hp := (splitPositive_posDef A B t).isStrictlyPositive
  have hlog : CFC.log (splitPositive A B t)⁻¹ = -CFC.log (splitPositive A B t) := by
    have h := CFC.log_exp _ (IsSelfAdjoint.log (a := splitPositive A B t)).neg
    rwa [Matrix.exp_neg, CFC.exp_log _ hp] at h
  dsimp only [transportedLog]
  rw [splitTransport_neg ha hb, splitPositive_neg ha hb, hlog, mul_neg, neg_mul, smul_neg]

end Lean4QIntegrability.AlternatingPXP.MatrixPath
