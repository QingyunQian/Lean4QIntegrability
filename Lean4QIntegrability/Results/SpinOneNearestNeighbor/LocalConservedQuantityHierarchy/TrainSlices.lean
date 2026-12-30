module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCrossing
public import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Basic
import all Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Reading one-site commutants of the strict interaction

In an off-diagonal slice at one endpoint, deleting lower terms
changes only the scalar part of the matrix on the other endpoint.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges (siteMap)
open Lean4QIntegrability.HokkyoNonintegrability (InjectiveInteraction IsStrictPart)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section


def mirror (A : Bond) : Bond :=
  Matrix.of fun s t => A ![s 1,s 0] ![t 1,t 0]

def slice (A : Bond) (i j : Fin 3) : AuxC :=
  Matrix.of fun x y => A ![i,x] ![j,y]

def Lower (A : Bond) : Prop :=
  ∃ X Y : AuxC, A = Op.site X 0 + Op.site Y 1

theorem mirror_sub (A B : Bond) : mirror (A - B) = mirror A - mirror B := by
  ext s t
  rfl

theorem Lower.mirror {A : Bond} (h : Lower A) :
    Lower (Train.mirror A) := by
  obtain ⟨X,Y,rfl⟩ := h
  refine ⟨Y, X, ?_⟩
  ext s t
  simp [Train.mirror, Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_comm, add_comm]

theorem lower_strict (h : Bond) : Lower (h - strictPart h) := by
  let X : AuxC := Matrix.of fun x y => ∑ z, h ![x,z] ![y,z]
  let Y : AuxC := Matrix.of fun x y => ∑ z, h ![z,x] ![z,y]
  let c : ℂ := (3 : ℂ)⁻¹
  let t := h.trace / (3 : ℂ) ^ 2
  have one : siteMap 0 (1 : AuxC) = 1 := by
    change Op.site (1 : AuxC) (0 : Fin 2) = 1
    ext s t
    have eq : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a,b⟩; funext i; fin_cases i <;> assumption
    by_cases a : s 0 = t 0 <;> by_cases b : s 1 = t 1 <;>
      simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply, eq, a, b]
  refine ⟨c • X - t • (1 : AuxC), c • Y, ?_⟩
  change h - (h - c • siteMap 0 X - c • siteMap 1 Y + t • (1 : Bond)) =
    siteMap 0 (c • X - t • (1 : AuxC)) + siteMap 1 (c • Y)
  rw [map_sub, map_smul, map_smul, map_smul, one]
  abel

def pairIndex : (Fin 3 × Fin 3) ≃ (Config 2) where
  toFun t := ![t.1,t.2]
  invFun s := (s 0,s 1)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem sum_two (f : (Config 2) → ℂ) : ∑ z, f z = ∑ i, ∑ j, f ![i,j] := by
  rw [← pairIndex.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem site_eq (X : AuxC) (i j x y : Fin 3) :
    Op.site X (1 : Fin 2) ![i,x] ![j,y] = if i = j then X x y else 0 := by
  simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply]

theorem mirror_mul (A B : Bond) : mirror (A * B) = mirror A * mirror B := by
  ext s t
  simp only [mirror, Matrix.of_apply, Matrix.mul_apply, sum_two]
  exact Finset.sum_comm

theorem mirror_site (X : AuxC) : mirror (Op.site X 0) = Op.site X 1 := by
  ext s t
  simp [mirror, Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_comm]


theorem nonscalar_part {h u : Bond} (low : Lower (h - u))
    (X : AuxC) (cm : Commute u (Op.site X 1)) {a b : Site} (ne : a ≠ b) :
    ⁅slice h a b, X⁆ = 0 := by
  have z : ⁅slice u a b, X⁆ = 0 := by
    rw [Ring.lie_def, sub_eq_zero]
    ext x y
    have e := congrFun (congrFun cm.eq ![a,x]) ![b,y]
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_two, sum_two,
      Finset.sum_eq_single b, eq_comm, Finset.sum_eq_single a] at e
    · simpa [site_eq, Matrix.mul_apply, slice] using e.symm
    · intro k _ hk
      simp [site_eq, Ne.symm hk]
    · simp
    · intro k _ hk
      simp [site_eq, hk]
    · simp
  obtain ⟨U,V,e⟩ := low
  have diff : slice h a b - slice u a b = U a b • (1 : AuxC) := by
    ext x y
    have eq := congrFun (congrFun e ![a,x]) ![b,y]
    change (h - u) ![a,x] ![b,y] = _
    rw [eq]
    simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, ne]
  rw [← sub_add_cancel (slice h a b) (slice u a b), diff, add_lie, z]
  simp [Ring.lie_def]

theorem strict (h : Bond) : IsStrictPart h (strictPart h) :=
  Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.isStrictPart_strictPart
    (by decide) h

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
