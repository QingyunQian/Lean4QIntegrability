module

public import Lean4QIntegrability.Criteria.RegularTwoParameterRMatrix.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Difference-form witnesses for the spin-one chains

A scalar prefactor changes the derivative at zero by a scalar shift. After this
normalization the spectral difference is rescaled by the physical coupling.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.RegularTwoParameterRMatrix
open ReshetikhinCondition (leftBond rightBond IsBondDensity)
open GeneralizedReshetikhinCondition (strictPart)
open scoped Matrix.Norms.Operator

noncomputable section

abbrev Bond := Op (Fin 3) (Fin 2)

def AdditiveBraid (M : ℂ → Bond) : Prop :=
  ∀ x y, rightBond (M x) * leftBond (M (x + y)) * rightBond (M y) =
    leftBond (M y) * rightBond (M (x + y)) * leftBond (M x)

/-- The derivative is taken before scaling the spectral parameter. -/
structure Solution (M : ℂ → Bond) (G : Bond) : Prop where
  analytic : ∀ z, AnalyticAt ℂ M z
  regular : M 0 = 1
  braid : AdditiveBraid M
  tangent : HasDerivAt M G 0

theorem AdditiveBraid.smul {M : ℂ → Bond} (h : AdditiveBraid M) (f : ℂ → ℂ) :
    AdditiveBraid (fun z => f z • M z) := by
  intro x y
  have l (c : ℂ) (A : Bond) : leftBond (c • A) = c • leftBond A :=
    Op.embed_smul _ _ _
  have r (c : ℂ) (A : Bond) : rightBond (c • A) = c • rightBond A :=
    Op.embed_smul _ _ _
  simp only [l, r, smul_mul_assoc, mul_smul_comm, smul_smul, h x y]
  congr 1
  ring

/-- Neither cancellation nor nonvanishing of the scalar at other points is needed. -/
theorem Solution.shift {M : ℂ → Bond} {G : Bond} (h : Solution M G) (c : ℂ) :
    Solution (fun z => (1 + c * z) • M z) (G + c • (1 : Bond)) where
  analytic z := (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).smul (h.analytic z)
  regular := by simp [h.regular]
  braid := h.braid.smul _
  tangent := by
    have d := ((hasDerivAt_id' (0 : ℂ)).const_mul c).const_add 1
    convert d.smul h.tangent using 1
    · rfl
    · simp [h.regular]

def scaled (M : ℂ → Bond) (J : ℝ) : Checked 3 :=
  fun z => M (Complex.I * J * (z.1 - z.2))

theorem Solution.density_eq {M : ℂ → Bond} {G : Bond} (h : Solution M G) (J r : ℝ) :
    density (scaled M J) r = (J : ℂ) • G := by
  have d := ((hasDerivAt_id' (r : ℂ)).sub_const (r : ℂ)).const_mul (Complex.I * J)
  have e : HasDerivAt (fun u : ℂ => scaled M J (u, r)) ((Complex.I * J) • G) r := by
    convert h.tangent.scomp_of_eq (r : ℂ) d (by simp) using 1
    · rfl
    · rfl
    simp
  unfold density
  erw [e.deriv]
  rw [smul_smul, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

theorem Solution.braid_scaled {M : ℂ → Bond} {G : Bond} (h : Solution M G)
    (J : ℝ) (u v w : ℂ) : Braid (scaled M J) u v w := by
  unfold Braid scaled
  rw [show Complex.I * J * (u - w) =
    Complex.I * J * (u - v) + Complex.I * J * (v - w) by ring]
  exact h.braid _ _

/-- A nonzero transition changing both sites survives the strict-part projection. -/
theorem strict_ne {A : Bond} (s t : Fin 2 → Fin 3) (h₀ : s 0 ≠ t 0) (h₁ : s 1 ≠ t 1)
    (h : A s t ≠ 0) : strictPart A ≠ 0 := by
  have ne : s ≠ t := fun e => h₀ (congrFun e 0)
  intro eq
  have e := congrArg (fun X : Bond => X s t) eq
  apply h
  simpa [strictPart, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply,
    h₀, h₁, ne] using e

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
