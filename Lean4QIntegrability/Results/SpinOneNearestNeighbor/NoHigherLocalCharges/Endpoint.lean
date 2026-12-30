module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Probes
public import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Basic
import all Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Injectivity of either endpoint

The strict projection subtracts only one-site operators. When the
commutator with an operator at either end is zero, the frame then
forces that operator to be scalar, and its trace finishes the test.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges (siteMap)
open Lean4QIntegrability.HokkyoNonintegrability (InjectiveInteraction IsStrictPart)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

theorem lower_strict (h : Bond) : Lower (h - strictPart h) := by
  let X : Site := Matrix.of fun x y => ∑ z, h ![x,z] ![y,z]
  let Y : Site := Matrix.of fun x y => ∑ z, h ![z,x] ![z,y]
  let c : ℂ := (3 : ℂ)⁻¹
  let t := h.trace / (3 : ℂ) ^ 2
  have one : siteMap 0 (1 : Site) = 1 := by
    change Op.site (1 : Site) (0 : Fin 2) = 1
    ext s t
    have eq : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a,b⟩; funext i; fin_cases i <;> assumption
    by_cases a : s 0 = t 0 <;> by_cases b : s 1 = t 1 <;>
      simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply, eq, a, b]
  refine ⟨c • X - t • (1 : Site), c • Y, ?_⟩
  change h - (h - c • siteMap 0 X - c • siteMap 1 Y + t • (1 : Bond)) =
    siteMap 0 (c • X - t • (1 : Site)) + siteMap 1 (c • Y)
  rw [map_sub, map_smul, map_smul, map_smul, one]
  abel

def pairIndex : (Fin 3 × Fin 3) ≃ Pair where
  toFun t := ![t.1,t.2]
  invFun s := (s 0,s 1)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem sum_two (f : Pair → ℂ) : ∑ z, f z = ∑ i, ∑ j, f ![i,j] := by
  rw [← pairIndex.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem site_eq (X : Site) (i j x y : Fin 3) :
    Op.site X (1 : Fin 2) ![i,x] ![j,y] = if i = j then X x y else 0 := by
  simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply]

theorem cut_commutes {u : Bond} (X : Site) (cm : Commute u (Op.site X 1)) (i j : Fin 3) :
    ⁅cut u i j, X⁆ = 0 := by
  have z (a b : Fin 3) : ⁅block u a b, X⁆ = 0 := by
    rw [Ring.lie_def, sub_eq_zero]
    ext x y
    have e := congrFun (congrFun cm.eq ![a,x]) ![b,y]
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_two, sum_two,
      Finset.sum_eq_single b, eq_comm, Finset.sum_eq_single a] at e
    · simpa [site_eq, Matrix.mul_apply, block] using e.symm
    · intro k _ hk
      simp [site_eq, Ne.symm hk]
    · simp
    · intro k _ hk
      simp [site_eq, hk]
    · simp
  by_cases e : i = j <;> simp [cut, e, sub_lie, z]

theorem mirror_mul (A B : Bond) : mirror (A * B) = mirror A * mirror B := by
  ext s t
  simp only [mirror, Matrix.of_apply, Matrix.mul_apply, sum_two]
  exact Finset.sum_comm

theorem mirror_site (X : Site) : mirror (Op.site X 0) = Op.site X 1 := by
  ext s t
  simp [mirror, Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_comm]

theorem Spanning.right_inj {h : Bond} {G : Frame} (span : Spanning h G)
    {u : Bond} (hu : Lower (h - u)) (X : Site) (tr : X.trace = 0)
    (cm : Commute u (Op.site X 1)) : X = 0 := by
  apply Scalar.trace_eq_zero _ tr
  apply span.detects
  intro i j
  have e := (hu.scalar i j).lie X
  rwa [cut_sub, sub_lie, cut_commutes X cm, sub_zero] at e

theorem injective {h : Bond} {G : Frame} (sym : mirror h = h) (span : Spanning h G) :
    InjectiveInteraction (strictPart h) := by
  intro X tr
  refine ⟨fun cm => ?_, span.right_inj (lower_strict h) X tr⟩
  have low := (lower_strict h).mirror
  rw [mirror_sub, sym] at low
  apply span.right_inj low X tr
  have e := congrArg mirror cm.eq
  rwa [mirror_mul, mirror_mul, mirror_site] at e

theorem strict (h : Bond) : IsStrictPart h (strictPart h) :=
  Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.isStrictPart_strictPart
    (by decide) h

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
