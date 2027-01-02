module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperClock
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A cubic polynomial for two adjacent commuting clock shifts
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

open Columns
open Clock (cycle up down act)
open scoped Matrix

theorem apply_cycle (a b c : ℂ) (i j : Site) :
    cycle a b c *ᵥ pair i j =
      a • pair i j + b • pair (up i) (down j) + c • pair (down i) (up j) := by
  funext s
  conv_lhs => rw [pair, Matrix.mulVec_single_one, Matrix.col_apply]
  simp [cycle, act, pair_apply]

theorem ud (i : Site) : up (down i) = i := by fin_cases i <;> rfl
theorem du (i : Site) : down (up i) = i := by fin_cases i <;> rfl
theorem uu (i : Site) : up (up i) = down i := by fin_cases i <;> rfl
theorem dd (i : Site) : down (down i) = up i := by fin_cases i <;> rfl

theorem cycle_comm (p q u v : ℂ) : Commute (cycle 0 p q) (cycle 0 u v) := by
  apply pair_ext
  intro i j
  simp only [← Matrix.mulVec_mulVec, apply_cycle, zero_smul, zero_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, ud, du]
  module

theorem cycle_square (p q d : ℂ) (a : p ^ 2 = d * q) (b : q ^ 2 = d * p)
    (f : 2 * p * q = 2 / 9) :
    cycle 0 p q * cycle 0 p q = d • cycle 0 p q + (2 / 9 : ℂ) • (1 : Bond) := by
  apply pair_ext
  intro i j
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, apply_cycle, zero_smul, zero_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    ud, du, uu, dd]
  rw [← f]
  simp only [smul_add, smul_smul, ← sq, a, b]
  module

theorem cubed {A B : TL.Triple} (h : Commute A B)
    (a : A * A = (1 / 3 : ℂ) • A + (2 / 9 : ℂ) • (1 : TL.Triple))
    (b : B * B = (-1 / 3 : ℂ) • B + (2 / 9 : ℂ) • (1 : TL.Triple)) :
    (A + B) * ((A + B) * (A + B)) = A + B := by
  have ab : (A + B) * (A + B) =
      (1 / 3 : ℂ) • A + (-1 / 3 : ℂ) • B + (4 / 9 : ℂ) • (1 : TL.Triple) + (2 : ℂ) • (A * B) := by
    rw [add_mul, mul_add, mul_add, h.symm.eq, a, b]
    module
  have r : A * (A * B) = (1 / 3 : ℂ) • (A * B) + (2 / 9 : ℂ) • B := by
    rw [← mul_assoc, a, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have s : B * (A * B) = (-1 / 3 : ℂ) • (A * B) + (2 / 9 : ℂ) • A := by
    rw [h.symm.left_comm, b, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  rw [ab]
  simp only [mul_add, add_mul, mul_smul_comm, mul_one, r, s, h.symm.eq, a, b]
  module

def p : ℂ := -(1 + 3 * x) / 6
def q : ℂ := -(1 - 3 * x) / 6
def U := cycle 0 p q
def T := cycle 0 (-1 / 3) (-1 / 3)

theorem sqU : U * U = (1 / 3 : ℂ) • U + (2 / 9 : ℂ) • (1 : Bond) := by
  apply cycle_square
  · unfold p q; linear_combination xsq / 4
  · unfold p q; linear_combination xsq / 4
  · unfold p q; linear_combination -xsq / 2

theorem sqT : T * T = (-1 / 3 : ℂ) • T + (2 / 9 : ℂ) • (1 : Bond) := by
  apply cycle_square <;> norm_num

theorem shifted {A : Bond} {d : ℂ} (a : A * A = d • A + (2 / 9 : ℂ) • (1 : Bond))
    (e : Fin 2 ↪ Fin 3) : Op.embed e A * Op.embed e A =
      d • Op.embed e A + (2 / 9 : ℂ) • (1 : TL.Triple) := by
  rw [← Op.embed_mul, a, Op.embed_add, Op.embed_smul, Op.embed_smul, Op.embed_one]

def plus := leftBond U + rightBond T
def minus := leftBond T + rightBond U
def block := leftBond K + rightBond K

theorem plus_cubed : plus * (plus * plus) = plus :=
  cubed (Clock.commute _ _ _ _ _ _) (shifted sqU _) (shifted sqT _)

theorem minus_cubed : minus * (minus * minus) = minus := by
  unfold minus
  rw [add_comm]
  exact cubed (Clock.commute _ _ _ _ _ _).symm (shifted sqU _) (shifted sqT _)

theorem coupled (a b c d : ℂ) :
    Commute block (leftBond (cycle 0 a b) + rightBond (cycle 0 c d)) := by
  apply Commute.add_left <;> apply Commute.add_right
  · exact (cycle_comm _ _ _ _).map (emb _)
  · exact Clock.commute _ _ _ _ _ _
  · exact (Clock.commute _ _ _ _ _ _).symm
  · exact (cycle_comm _ _ _ _).map (emb _)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
