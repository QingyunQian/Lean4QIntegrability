module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# A uniform field for a spin-one difference solution

Use the braid rearrangement of the spin-half R-matrix proof
(`SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Braid`). Here the exchange
can be any analytic difference solution commuting with the sum of the fields.
The derivative away from zero conjugates the exchange by a one-site unitary.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.RegularTwoParameterRMatrix
open ReshetikhinCondition (leftBond rightBond)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
open NormedSpace
open scoped Matrix.Norms.Operator

noncomputable section

namespace Dressing

abbrev Triple := Op (Fin 3) (Fin 3)
abbrev Site := Matrix (Fin 3) (Fin 3) ℂ

def dressed (M : ℂ → Bond) (J : ℝ) (G : Bond) : Checked 3 :=
  fun p => exp (p.1 • G) * scaled M J p * exp (-p.2 • G)

-- Move the exponentials to the two ends of the braid. X and Y are the same
-- one-site evolution on the first and second factors, respectively.
private theorem dress {M : Type} [Monoid M] (X Y : ℂ → M)
    (xy : ∀ s t, Commute (X s) (Y t)) (xx : ∀ s t, Commute (X s) (X t))
    (inv : ∀ t, X (-t) * X t = 1) (invY : ∀ t, Y (-t) * Y t = 1)
    (A B D P Q S : M)
    (ha : ∀ t, Commute (Y t * X t) A) (hd : ∀ t, Commute (X t * Y t) D)
    (hq : ∀ t, Commute (X t * Y t) Q)
    (hb : ∀ t, Commute (X t) B) (hp : ∀ t, Commute (X t) P)
    (hs : ∀ t, Commute (X t) S) (h : P * Q * S = A * B * D) (u v w : ℂ) :
    Y u * P * Y (-v) * (X u * Q * X (-w)) * (Y v * S * Y (-w)) =
      X v * A * X (-w) * (Y u * B * Y (-w)) * (X u * D * X (-v)) := by
  have twist : Y (-v) * Q * Y v = X v * Q * X (-v) := by
    have e := congrArg (fun z => Y (-v) * z * X (-v)) (hq v).eq
    simp only [(xy v v).eq, ← mul_assoc, invY, one_mul] at e
    rw [mul_assoc _ (X v), (xx v (-v)).eq, inv, mul_one] at e
    exact e.symm
  have l : Y u * P * Y (-v) * (X u * Q * X (-w)) * (Y v * S * Y (-w)) =
      X v * (Y u * X u) * (P * Q * S) * (X (-w) * Y (-w)) * X (-v) := by
    simp only [mul_assoc]
    rw [(xy u (-v)).symm.left_comm, (hp u).symm.left_comm, (xy (-w) v).left_comm,
      (hs (-w)).left_comm, ← mul_assoc (Y (-v)) Q, ← mul_assoc (Y (-v) * Q), twist]
    simp only [mul_assoc]
    rw [(hp v).symm.left_comm, (xx u v).left_comm, (xy v u).symm.left_comm,
      (hs (-v)).left_comm, (xx (-v) (-w)).left_comm, (xy (-v) (-w)).eq]
  rw [l, h]
  simp only [mul_assoc]
  rw [(xy (-w) u).left_comm, (hb (-w)).left_comm, (xy u (-w)).symm.left_comm,
    (xx (-w) u).left_comm, (hb u).symm.left_comm, ← mul_assoc (Y u) (X u),
    (ha u).left_comm, ← mul_assoc (X (-w)) (Y (-w)), (hd (-w)).symm.left_comm]
  simp only [mul_assoc]

private theorem embed_exp (e : Fin 2 ↪ Fin 3) (G : Bond) :
    Op.embed e (exp G) = exp (Op.embed e G) := by
  let f : Bond →+* Triple :=
    { toFun := Op.embed e
      map_zero' := Op.embed_zero e
      map_add' := Op.embed_add e
      map_one' := Op.embed_one e
      map_mul' := Op.embed_mul e }
  exact map_exp f (Op.embedLinear e).continuous_of_finiteDimensional G

private theorem site_commute (M : Site) :
    Commute (Op.site M (0 : Fin 3)) (Op.site M 1) := by
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext k
  fin_cases k <;> simp

def Symmetry (M : ℂ → Bond) (V : Site) : Prop :=
  ∀ z, Commute (Op.site V (0 : Fin 2) + Op.site V 1) (M z)

variable {M : ℂ → Bond} {A : Bond}

private theorem total_commute (V : Site) (h : Symmetry M V) (s : ℂ) :
    Commute (Op.site V (0 : Fin 3) + Op.site V 1) (leftBond (M s)) := by
  have e := congrArg (leftBond (d := 3)) (h s).eq
  simp only [leftBond, Op.embed_mul, Op.embed_add, embed_site] at e
  exact e

theorem braid (h : Solution M A) (J : ℝ) (V : Site) (hv : Symmetry M V) (u v w : ℂ) :
    Braid (dressed M J (Complex.I • Op.site V 0)) u v w := by
  let X := fun t : ℂ => exp (t • Complex.I • Op.site V (0 : Fin 3))
  let Y := fun t : ℂ => exp (t • Complex.I • Op.site V (1 : Fin 3))
  have xy (s t : ℂ) : Commute (X s) (Y t) :=
    ((((site_commute V).smul_left Complex.I).smul_right Complex.I).smul_left s |>.smul_right t).exp
  have inv (G : Triple) (t : ℂ) : exp (-t • G) * exp (t • G) = 1 := by
    erw [← exp_add_of_commute (((Commute.refl G).smul_left (-t)).smul_right t)]
    simp
  have left (s t : ℂ) : Commute (X t * Y t) (leftBond (M s)) := by
    unfold X Y
    erw [← exp_add_of_commute ((((site_commute V).smul_left Complex.I).smul_right Complex.I
      |>.smul_left t).smul_right t), ← smul_add, ← smul_add]
    exact (((total_commute V hv s).smul_left _).smul_left _).exp_left
  have right (s t : ℂ) : Commute (X t) (rightBond (M s)) := by
    have q := commute_site_embed
      (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) V (M s) (i := 0) (by decide)
    exact ((q.smul_left _).smul_left _).exp_left
  simp only [Braid, dressed, scaled, leftBond, rightBond, Op.embed_mul, embed_exp, Op.embed_smul,
    embed_site]
  exact dress X Y xy (fun s t => (((Commute.refl _).smul_left s).smul_right t).exp)
    (inv _) (inv _) _ _ _ _ _ _ (fun t => by rw [(xy t t).symm.eq]; exact left _ t)
    (left _) (left _) (right _) (right _) (right _) (h.braid_scaled J u v w) u v w

theorem analytic (h : Solution M A) (J : ℝ) (G : Bond) (p : ℂ × ℂ) :
    AnalyticAt ℂ (dressed M J G) p := by
  have a : AnalyticAt ℂ (fun q : ℂ × ℂ => Complex.I * J * (q.1 - q.2)) p :=
    analyticAt_const.mul (analyticAt_fst.sub analyticAt_snd)
  have b : AnalyticAt ℂ (scaled M J) p := (h.analytic _).comp a
  have x : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (q.1 • G)) p :=
    (exp_analytic _).comp (analyticAt_fst.smul analyticAt_const)
  have y : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (-q.2 • G)) p :=
    (exp_analytic _).comp (analyticAt_snd.neg.smul analyticAt_const)
  exact (x.mul b).mul y

theorem regular (h : Solution M A) (J : ℝ) (G : Bond) (z : ℂ) :
    dressed M J G (z, z) = 1 := by
  simp only [dressed, scaled, sub_self, mul_zero, h.regular, mul_one, neg_smul]
  erw [← exp_add_of_commute ((Commute.refl (z • G)).neg_right)]
  simp

theorem density_eq (h : Solution M A) (J : ℝ) (H : Bond) (t : ℝ) :
    density (dressed M J (Complex.I • H)) t =
      exp ((t : ℂ) • Complex.I • H) * ((J : ℂ) • A) * exp (-(t : ℂ) • Complex.I • H) + H := by
  let G := Complex.I • H
  have deriv : HasDerivAt (fun u : ℂ => scaled M J (u, t)) ((Complex.I * J) • A) t := by
    have d := ((hasDerivAt_id' (t : ℂ)).sub_const (t : ℂ)).const_mul (Complex.I * J)
    convert h.tangent.scomp_of_eq (t : ℂ) d (by simp) using 1
    · rfl
    · rfl
    simp
  have d := ((hasDerivAt_exp_smul_const' G (t : ℂ)).mul deriv).mul_const
    (exp (-(t : ℂ) • G))
  have inv : exp ((t : ℂ) • G) * exp (-(t : ℂ) • G) = 1 := by
    simpa only [dressed, scaled, sub_self, mul_zero, h.regular, mul_one] using regular h J G t
  unfold density
  erw [d.deriv]
  simp only [scaled, sub_self, mul_zero, h.regular, mul_one, add_mul, mul_assoc G]
  erw [inv, mul_one]
  simp only [G, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul]
  rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_one_mul, neg_neg, add_comm]
  rfl

theorem hermitian (h : Solution M A) (J : ℝ) (H : Bond) (hH : H.IsHermitian)
    (hA : ((J : ℂ) • A).IsHermitian) (t : ℝ) :
    (density (dressed M J (Complex.I • H)) t).IsHermitian := by
  rw [density_eq h J H]
  apply Matrix.IsHermitian.add _ hH
  have e : exp (-(t : ℂ) • Complex.I • H) =
      (exp ((t : ℂ) • Complex.I • H)).conjTranspose := by
    rw [← Matrix.exp_conjTranspose]
    simp [Matrix.conjTranspose_smul, hH.eq]
  rw [e]
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, mul_assoc]

end Dressing

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
