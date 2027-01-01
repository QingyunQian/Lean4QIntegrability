module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.DGReflect
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.ClockSolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Normalized clock generators on the superintegrable line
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

open Clock (cycle up down act)

def x : ℂ := Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
def b : ℂ := -(1 + x) / 6
def c : ℂ := -(1 - x) / 6
def weight : Site → ℂ := ![0,-1 / 3, 1 / 3]
def field : TL.Local := Matrix.diagonal weight
def V (i : Fin 2) : Bond := Op.site field i
def K := cycle 0 b c
def h := V 0 + V 1
def g := ⁅K, h⁆

theorem xsq : x ^ 2 = -(1 / 3 : ℂ) := by
  rw [x, mul_pow, Complex.I_sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem xstar : star x = -x := by simp [x]

theorem bn : b ≠ 0 := by
  intro t
  have s : x = -1 := by unfold b at t; linear_combination -6 * t
  have u := xsq
  rw [s] at u
  norm_num at u

theorem adjacent : Commute (leftBond K) (rightBond K) := Clock.commute 0 b c 0 b c

theorem hermK : K.IsHermitian := by
  have u : star b = c := by rw [b, c, star_div₀, star_neg, star_add, xstar, star_one]; norm_num [sub_eq_add_neg]
  have v : star c = b := by rw [← u, star_star]
  ext s t
  have one (a : Prop) [Decidable a] :
      star (if a then (1 : ℂ) else 0) = if a then 1 else 0 := by split <;> simp
  simp only [Matrix.conjTranspose_apply, K, cycle, Matrix.of_apply, act,
    smul_eq_mul, star_add, star_mul, one, u, v]
  generalize s 0 = i, s 1 = j, t 0 = p, t 1 = q
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    norm_num [up, down]

theorem hermV : field.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [field, weight]

theorem pot (i : Fin 2) :
    V i = Matrix.diagonal (fun s : Config 2 => weight (s i)) := by
  ext s t
  have same : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨u, v⟩; funext j; fin_cases j <;> assumption
  fin_cases i <;>
    simp [V, Op.site, field, Op.tensor_apply, Fin.prod_univ_two, Matrix.diagonal_apply,
      Matrix.one_apply, same] <;> split_ifs <;> simp_all

theorem comm_entry (X : Bond) (s t : Config 2) :
    ⁅h, X⁆ s t = ((weight (s 0) + weight (s 1)) - (weight (t 0) + weight (t 1))) * X s t := by
  rw [h, add_lie, Ring.lie_def, Ring.lie_def, pot, pot, Matrix.add_apply, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal]
  ring

theorem field_cubic : Cubic h K := by
  ext s t
  simp only [comm_entry, K, cycle, Matrix.of_apply, act, smul_eq_mul]
  generalize s 0 = i, s 1 = j, t 0 = p, t 1 = q
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    norm_num [up, down, weight]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
