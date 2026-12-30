module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# A two-color braid on three states

The outer levels have one color and the middle level the other. Unequal
colors can exchange. Like colors acquire a scalar depending only on their
common color, with no permutation of the two outer levels.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.XXC

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix

noncomputable section

def raw (a d r : ℂ) : Bond := (Weights.mk a a d r 0 0).bond

def R (a : Bool → ℂ) (u : ℂ) : Bond := 1 + raw (a false - 1) (a true - 1) u

theorem linear (a d r : ℂ) :
    raw a d r = a • raw 1 0 0 + d • raw 0 1 0 + r • raw 0 0 1 := by
  ext s t
  simp only [raw, Weights.bond, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
  generalize t 0 = i, t 1 = j
  fin_cases i <;> fin_cases j <;> simp [Weights.act, mul_ite]

private def color : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => false

private def act (a : Bool → ℂ) (u : ℂ) (v : Fin 3 → Fin 3 → State) (i j : Fin 3) : State :=
  if color i = color j then a (color i) • v i j else v i j + u • v j i

private theorem left (a : Bool → ℂ) (u : ℂ) (i j k : Fin 3) :
    leftBond (R a u) *ᵥ ket i j k = act a u (fun x y => ket x y k) i j := by
  have add (A : Bond) : leftBond (1 + A) = 1 + leftBond A := by
    rw [leftBond, leftBond, Op.embed_add, Op.embed_one]
  rw [R, add, Matrix.add_mulVec, Matrix.one_mulVec, raw, left_act]
  fin_cases i <;> fin_cases j <;> simp [Weights.act, act, color] <;> module

private theorem right (a : Bool → ℂ) (u : ℂ) (i j k : Fin 3) :
    rightBond (R a u) *ᵥ ket i j k = act a u (ket i) j k := by
  have add (A : Bond) : rightBond (1 + A) = 1 + rightBond A := by
    rw [rightBond, rightBond, Op.embed_add, Op.embed_one]
  rw [R, add, Matrix.add_mulVec, Matrix.one_mulVec, raw, right_act]
  fin_cases j <;> fin_cases k <;> simp [Weights.act, act, color] <;> module

private def remainder (A B C : Bool → ℂ) (i j k : Fin 3) : State :=
  if color i = color j then
    if color j = color k then 0 else
      -(A (color i) • ket i j k) - B (color i) • ket i k j
  else if color j = color k then
    A (color j) • ket i j k + C (color j) • ket j i k
  else B (color i) • ket j i k - C (color i) • ket i k j

private theorem column (a b c : Bool → ℂ) (u v w : ℂ) (i j k : Fin 3) :
    (rightBond (R a u) * leftBond (R b v) * rightBond (R c w) -
      leftBond (R c w) * rightBond (R b v) * leftBond (R a u)) *ᵥ ket i j k =
    remainder (fun s => a s * c s - b s - u * w) (fun s => a s * v - b s * u - w)
      (fun s => c s * v - b s * w - u) i j k := by
  revert i j k
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      left, right, act, remainder, color, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    module

theorem braid (a b c : Bool → ℂ) (u v w : ℂ)
    (h₀ : ∀ s, a s * c s - b s - u * w = 0)
    (h₁ : ∀ s, a s * v - b s * u - w = 0)
    (h₂ : ∀ s, c s * v - b s * w - u = 0) :
    rightBond (R a u) * leftBond (R b v) * rightBond (R c w) =
      leftBond (R c w) * rightBond (R b v) * leftBond (R a u) := by
  apply sub_eq_zero.mp
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  simpa [remainder, h₀, h₁, h₂, ket, hs] using column a b c u v w (s 0) (s 1) (s 2)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.XXC
