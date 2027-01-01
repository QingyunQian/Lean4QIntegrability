module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperGeometry
import Mathlib.Tactic.Abel

/-!
# A leading string which grows equally from either end

The two end terms add in the full commutator, since the right growth
operator of the library uses the reversed bracket.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

theorem map_br {m n : ℕ} (f : Endo m →+* Endo n) (X Y : Endo m) :
    f ⁅X, Y⁆ = ⁅f X, f Y⁆ := by rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

theorem left_g : leftBond g = ⁅leftBond K, leftBond (V 0) + leftBond (V 1)⁆ := by
  rw [← front_left, g, h, map_br, map_add, front_left, front_left, front_left]

theorem right_g : rightBond g = ⁅rightBond K, rightBond (V 0) + rightBond (V 1)⁆ := by
  rw [← back_right, g, h, map_br, map_add, back_right, back_right, back_right]

theorem both_sides :
    ⁅leftBond g, rightBond K⁆ = ⁅rightBond g, leftBond K⁆ := by
  have f : Commute (leftBond (V 0)) (rightBond K) := by
    rw [← front_left, ← tail_right]
    exact skip 1 K
  rw [left_g, right_g, lie_lie, lie_lie (rightBond K), adjacent.lie_eq,
    adjacent.symm.lie_eq, lie_zero, lie_zero, sub_zero, sub_zero, add_lie,
    add_lie, f.lie_eq, far.symm.lie_eq, zero_add, add_zero, ← overlap]
  rw [neg_comm (rightBond K) (leftBond (V 1)), neg_comm (leftBond K) (leftBond (V 1)),
    lie_neg, lie_neg, leibniz_lie (leftBond K), adjacent.lie_eq, zero_lie, zero_add]

def word : (n : ℕ) → Endo (n + 2)
  | 0 => K
  | n + 1 => ⁅front (n + 1) g, tail (n + 2) (word n)⁆

theorem extend_right (n : ℕ) :
    word (n + 1) = ⁅back (n + 1) g, init (n + 2) (word n)⁆ := by
  induction n with
  | zero =>
    change ⁅front 1 g, tail 2 K⁆ = ⁅back 1 g, front 1 K⁆
    rw [front_left, tail_right, back_right, front_left]
    exact both_sides
  | succ n ih =>
    conv_lhs => rw [word, ih]
    rw [map_br, back_push, ← interchange, leibniz_lie,
      (off g g n).lie_eq, zero_lie, zero_add, word, map_br, front_push]

theorem passive (n : ℕ) : Commute (front (n + 1) K) (tail (n + 2) (word n)) := by
  induction n with
  | zero =>
    rw [word, front_left, tail_right]
    exact adjacent
  | succ n ih =>
    rw [extend_right, map_br, back_push, ← interchange]
    have h := ih.map (init (n + 3))
    rw [front_push] at h
    rw [Ring.lie_def]
    exact ((off K g n).mul_right h).sub_right (h.mul_right (off K g n))

theorem extend_left (n : ℕ) :
    word (n + 1) = ⁅front (n + 1) K, tail (n + 2) ⁅front n (V 0), word n⁆⁆ := by
  rw [word, g, map_br, lie_lie, (passive n).lie_eq, lie_zero, sub_zero, h,
    map_add, add_lie, (skip _ _).lie_eq, zero_add, on_next, map_br]

theorem growth (n : ℕ) :
    growLeft g (word n) - growRight g (word n) = word (n + 1) + word (n + 1) := by
  change word (n + 1) - ⁅init (n + 2) (word n), back (n + 1) g⁆ = _
  rw [neg_comm, ← extend_right, sub_neg_eq_add]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
