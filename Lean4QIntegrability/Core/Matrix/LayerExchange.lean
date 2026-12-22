module

public import Lean4QIntegrability.Core.Matrix.Symmetry

/-! # Exchange of the two Hermitian layers

Exchanging the layers takes the product to its adjoint. The change of the
positive logarithm is exactly compensated by the change in the unitary
transport. No commutation of the two generators is required. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B M : Matrix ι ι ℂ}

private theorem positive_right (hu : IsUnit M) : (star M * M).PosDef := by
  simpa only [star_star] using posDef_mul_star hu.star

/-- The left polar factor of the adjoint is the adjoint of the left polar factor. -/
public theorem polar_star (hu : IsUnit M) : polar (star M) = star (polar M) := by
  have hp := posDef_mul_star hu
  have hq := positive_right hu
  have e := intertwine_sqrt hq.posSemidef hp.posSemidef (J := star M)
    (by rw [mul_assoc])
  have h := intertwine_inv (IsStrictlyPositive.sqrt _ hq.isStrictlyPositive).isUnit
    (IsStrictlyPositive.sqrt _ hp.isStrictlyPositive).isUnit e
  have hh : (CFC.sqrt (M * star M)).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hs : star (CFC.sqrt (M * star M))⁻¹ = (CFC.sqrt (M * star M))⁻¹ := hh.inv
  rw [polar, polar, star_star, star_mul, hs, h]

private theorem positive_intertwines (hu : IsUnit M) :
    (star M * M) * star (polar M) = star (polar M) * (M * star M) := by
  let P := star M * M
  have hp : P.PosDef := positive_right hu
  have e := intertwine_sqrt hp.posSemidef hp.posSemidef (J := P) rfl
  have h := (IsStrictlyPositive.sqrt P hp.isStrictlyPositive).isUnit
  have hc := intertwine_inv h h e
  rw [← polar_star hu, polar, star_star]
  change P * ((CFC.sqrt P)⁻¹ * star M) = _
  rw [← mul_assoc, ← hc]
  simp only [P, mul_assoc]

variable {U V : ℝ → Matrix ι ι ℂ} {a b : ℝ}

private theorem adjoint_transport (hd : ContDiff ℝ ∞ U)
    (hu : ∀ t, U t ∈ unitaryGroup ι ℂ) (ha : U a = 1)
    (hv : Solves (generator U) a b 1 V) :
    Solves (generator (fun t => star (U t))) a b 1 (fun t => star (U t) * V t) := by
  refine ⟨by simp only [ha, hv.1, star_one, one_mul], ?_⟩
  intro t ht
  have d := (hd.differentiable (by simp) t).hasDerivAt
  have dm := d.star.mul d
  have hc : (fun x => star (U x)) * U = fun _ => 1 := by
    funext x
    exact mem_unitaryGroup_iff'.mp (hu x)
  rw [hc] at dm
  have hz := dm.unique (hasDerivAt_const t (1 : Matrix ι ι ℂ))
  have hneg : star (U t) * deriv U t = -(star (deriv U t) * U t) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  have dV := (d.star.hasDerivWithinAt (s := Icc a b)).mul (hv.2 t ht)
  have he : star (deriv U t) * V t + star (U t) * (generator U t * V t) =
      generator (fun x => star (U x)) t * (star (U t) * V t) := by
    have h := mem_unitaryGroup_iff.mp (hu t)
    unfold generator
    rw [d.star.deriv, star_star, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc (star (U t)), ← mul_assoc (star (U t)), hneg, neg_mul, neg_mul,
      mul_assoc (star (deriv U t)) (U t), h, mul_one, smul_mul_assoc, mul_assoc
      (star (deriv U t)) (U t), ← mul_assoc (U t), h, one_mul, smul_neg]
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, ← add_smul, add_halves, one_smul]
  rw [he] at dV
  exact dV

private theorem splitUnitary_zero : splitUnitary A B 0 = 1 := by
  simp [splitUnitary, polar, splitProduct, NormedSpace.exp_zero]

/-- Under exchange of the generators the unitary factor becomes its adjoint. -/
public theorem splitUnitary_swap (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    splitUnitary B A t = star (splitUnitary A B t) := by
  rw [splitUnitary, splitUnitary, ← star_splitProduct ha hb, polar_star (splitProduct_isUnit _ _ _)]

/-- Transport for the exchanged layers differs by the adjoint endpoint factor. -/
public theorem splitTransport_swap (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ)
    (ht : 0 ≤ t) : splitTransport B A t ht =
      star (splitUnitary A B t) * splitTransport A B t ht := by
  have h := adjoint_transport (contDiff_splitUnitary A B) (splitUnitary_mem A B)
    splitUnitary_zero (transport_solves (contDiff_splitUnitary A B) (splitUnitary_mem A B) ht)
  have e : splitUnitary B A = fun x => star (splitUnitary A B x) :=
    funext (splitUnitary_swap ha hb)
  rw [← e] at h
  exact transport_eqOn (contDiff_splitUnitary B A) (splitUnitary_mem B A)
    ht h (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)

/-- The transported logarithm is unchanged when the two layers are exchanged. -/
public theorem transportedLog_swap (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ)
    (ht : 0 ≤ t) : transportedLog B A t ht = transportedLog A B t ht := by
  have h : splitPositive B A t * star (splitUnitary A B t) =
      star (splitUnitary A B t) * splitPositive A B t := by
    rw [splitPositive, ← star_splitProduct ha hb, star_star]
    exact positive_intertwines (splitProduct_isUnit A B t)
  have hl := intertwine_log (splitPositive_posDef B A t).isHermitian
    (splitPositive_posDef A B t).isHermitian h
  have hu := mem_unitaryGroup_iff.mp (splitUnitary_mem A B t)
  dsimp only [transportedLog]
  rw [splitTransport_swap ha hb, star_mul, star_star, mul_assoc _ (CFC.log _),
    ← mul_assoc (CFC.log _), hl]
  simp only [mul_assoc, ← mul_assoc (splitUnitary A B t) (star (splitUnitary A B t)),
    hu, one_mul]

/-- Any operator exchanging the generators is a symmetry of the transported
logarithm. It need not square to the identity. -/
public theorem commute_transportedLog_of_swap (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h₁ : M * A = B * M) (h₂ : M * B = A * M) (t : ℝ) (ht : 0 ≤ t) :
    Commute M (transportedLog A B t ht) := by
  have h := intertwine_transportedLog hb ha ha hb h₁.symm h₂.symm t ht
  rw [transportedLog_swap ha hb] at h
  exact h.symm

end Lean4QIntegrability.MatrixPath
