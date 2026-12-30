module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Probes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# The local growth equation in block form

Subtract at either endpoint the diagonal entry with label 2. Both
two-site terms disappear and the surviving equation couples the
successive slices at their shared site.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

def Short (X : Triple) : Prop := ∃ U V : Bond, X = leftBond U + rightBond V

def tripleIndex : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun s := (s 0, s 1, s 2)
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl

theorem sum_three (f : (Fin 3 → Fin 3) → ℂ) :
    ∑ z, f z = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  rw [← tripleIndex.sum_comp f, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

theorem middle (A B : Bond) (i j k l x y : Fin 3) :
    ⁅leftBond A, rightBond B⁆ ![i,x,k] ![j,y,l] =
      ⁅block A i j, block (mirror B) k l⁆ x y := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sum_three, sum_three]
  simp only [leftBond_apply, rightBond_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Ring.lie_def, block, mirror, Matrix.of_apply]
  congr 1
  · rw [Finset.sum_eq_single j]
    · rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_eq_single k]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    · intro a _ ha
      simp [ha]
    · simp
  · rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_eq_single l]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp

theorem short_gives_link (h A B : Bond) (sym : mirror h = h)
    (low : Short (⁅leftBond h, rightBond B⁆ - ⁅leftBond A, rightBond h⁆)) :
    Linked h A (mirror B) := by
  obtain ⟨U,V,eq⟩ := low
  have raw (i j k l : Fin 3) :
      ⁅block h i j, block (mirror B) k l⁆ - ⁅block A i j, block h k l⁆ =
        (if k = l then block U i j else 0) + (if i = j then block (mirror V) k l else 0) := by
    ext x y
    have e := congrFun (congrFun eq ![i,x,k]) ![j,y,l]
    rw [Matrix.sub_apply, middle, middle, sym, Matrix.add_apply, leftBond_apply, rightBond_apply] at e
    rw [Matrix.sub_apply, e, Matrix.add_apply]
    by_cases a : i = j <;> by_cases b : k = l <;> simp [block, mirror, a, b]
  have first (i j k l : Fin 3) :
      ⁅cut h i j, block (mirror B) k l⁆ - ⁅cut A i j, block h k l⁆ =
        (if k = l then cut U i j else 0) := by
    by_cases a : i = j
    · subst j
      simp only [cut, ↓reduceIte, sub_lie]
      rw [sub_sub_sub_comm, raw, raw]
      split <;> simp
    · simp only [cut, ite_eq_right a, sub_zero, raw, add_zero]
  intro i j k l
  rw [Link, eq_comm, ← sub_eq_zero]
  have rhs (X : Bond) : cut X k l = block X k l - if k = l then block X 2 2 else 0 := rfl
  rw [rhs (mirror B), rhs h]
  by_cases b : k = l
  · subst l
    rw [ite_eq_left rfl, ite_eq_left rfl, lie_sub, lie_sub, sub_sub_sub_comm, first, first]
    simp
  · rw [ite_eq_right b, ite_eq_right b, sub_zero, sub_zero, first, ite_eq_right b]

theorem neighbor {h : Bond} {G : Frame} (sym : mirror h = h) (span : Spanning h G)
    (A B : Bond) (low : Short (⁅leftBond h, rightBond B⁆ - ⁅leftBond A, rightBond h⁆)) :
    ∃ c : ℂ, Lower (A - c • h) ∧ Lower (B - c • h) := by
  obtain ⟨c,ha,hb⟩ := span.proportional (short_gives_link h A B sym low)
  refine ⟨c,ha,?_⟩
  have m := hb.mirror
  rwa [mirror_sub, mirror_mirror, mirror_smul, sym] at m

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
