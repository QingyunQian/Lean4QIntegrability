module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The field cubic from the three elementary symmetric functions
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

structure Roots (f : Site → ℂ) (a d : ℂ) : Prop where
  center : f 0 + f 1 + f 2 = 0
  two : f 0 * f 1 + f 1 * f 2 + f 2 * f 0 = -3 * d
  three : f 0 * f 1 * f 2 = -2 * a * d

def Law (a d r s u v : ℂ) :=
  (r + s - (u + v)) * ((r + s - (u + v)) * (r + s - (u + v))) + 18 * a * (r * s - u * v) =
    27 * d * (r + s - (u + v))

variable {f : Site → ℂ} {a d : ℂ}

theorem law (h : Roots f a d) (i : Site) :
    Law a d (f (up i)) (f (down i)) (f i) (f i) := by
  have e : f (up i) + f (down i) = -f i := by
    fin_cases i <;> simp [up, down] <;> linear_combination h.center
  have g : f i * (f (up i) + f (down i)) + f (up i) * f (down i) = -3 * d := by
    fin_cases i <;> simp [up, down] <;> linear_combination h.two
  have u : f i * (f (up i) * f (down i)) = -2 * a * d := by
    fin_cases i <;> simp [up, down] <;> linear_combination h.three
  rw [e] at g
  unfold Law
  rw [e]
  linear_combination (18 * a + 27 * f i) * g - 27 * u

theorem exchange (h : Roots f a d) (i j : Site) :
    Law a d (f (up i)) (f (down j)) (f i) (f j) := by
  have cases : j = i ∨ j = up i ∨ j = down i := by fin_cases i <;> fin_cases j <;> decide
  rcases cases with rfl | rfl | rfl
  · exact law h _
  · rw [du]; unfold Law; ring
  · rw [dd]
    have w := law h (up i)
    rw [uu, du] at w
    unfold Law at *
    linear_combination -w

def field (f : Site → ℂ) := Matrix.diagonal f
def V (f : Site → ℂ) (i : Fin 2) : Bond := Op.site (field f) i
def h (f : Site → ℂ) := V f 0 + V f 1

theorem pot (f : Site → ℂ) (i : Fin 2) :
    V f i = Matrix.diagonal (fun s : Config 2 => f (s i)) := by
  ext s t
  have same : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨u, v⟩; funext j; fin_cases j <;> assumption
  fin_cases i <;>
    simp [V, Op.site, field, Op.tensor_apply, Fin.prod_univ_two, Matrix.diagonal_apply,
      Matrix.one_apply, same] <;> split_ifs <;> simp_all

theorem comm_entry (f : Site → ℂ) (X : Bond) (s t : Config 2) :
    ⁅h f, X⁆ s t = ((f (s 0) + f (s 1)) - (f (t 0) + f (t 1))) * X s t := by
  rw [h, add_lie, Ring.lie_def, Ring.lie_def, pot, pot, Matrix.add_apply, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_diagonal]
  ring

theorem prod_entry (f : Site → ℂ) (X : Bond) (s t : Config 2) :
    ⁅V f 0 * V f 1, X⁆ s t = (f (s 0) * f (s 1) - f (t 0) * f (t 1)) * X s t := by
  rw [Ring.lie_def, pot, pot, Matrix.diagonal_mul_diagonal, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem field_cubic (u : Roots f a d) (b c : ℂ) :
    Reduced (h f) (V f 0 * V f 1) (K b c) a d := by
  unfold Reduced
  ext s t
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, comm_entry, prod_entry]
  by_cases z : K b c s t = 0
  · simp [z]
  have l : Law a d (f (s 0)) (f (s 1)) (f (t 0)) (f (t 1)) := by
    by_cases r : s 0 = up (t 0) ∧ s 1 = down (t 1)
    · rw [r.1, r.2]; exact exchange u _ _
    have m : s 0 = down (t 0) ∧ s 1 = up (t 1) := by
      by_contra w
      exact z (by simp [K, cycle, act, r, w])
    rw [m.1, m.2]
    have y := exchange u (t 1) (t 0)
    unfold Law at *
    linear_combination y
  unfold Law at l
  linear_combination K b c s t * l

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
