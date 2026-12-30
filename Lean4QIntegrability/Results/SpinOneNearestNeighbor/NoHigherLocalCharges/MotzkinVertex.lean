module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Rigidity
import Mathlib.Tactic.FinCases

/-!
# A directed pair conversion

The diagonal is free. Equal hoppings move either species past a vacancy.
Only the ordered pair 02 converts to two vacancies.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open scoped Matrix

noncomputable section

open Results.SpinOneNearestNeighbor.ReshetikhinCondition (Two)
open Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial (ket ket_apply)

structure Vertex where
  z : Fin 3 → Fin 3 → ℂ
  r : ℂ
  q : ℂ

namespace Vertex

/-- Column action on a family of basis vectors, also usable with scalar entries. -/
def act (w : Vertex) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => w.z 0 0 • v 0 0
  | 0, 1 => w.z 0 1 • v 0 1 + w.r • v 1 0
  | 0, 2 => w.z 0 2 • v 0 2 + w.q • v 1 1
  | 1, 0 => w.z 1 0 • v 1 0 + w.r • v 0 1
  | 1, 1 => w.q • v 0 2 + w.z 1 1 • v 1 1
  | 1, 2 => w.z 1 2 • v 1 2 + w.r • v 2 1
  | 2, 0 => w.z 2 0 • v 2 0
  | 2, 1 => w.z 2 1 • v 2 1 + w.r • v 1 2
  | 2, 2 => w.z 2 2 • v 2 2

def bond (w : Vertex) : Two :=
  Matrix.of fun s t =>
    w.act (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (t 0) (t 1)

theorem left_act (w : Vertex) (i j k : Fin 3) :
    leftBond w.bond *ᵥ ket i j k = w.act (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [Vertex.bond, Vertex.act, ket_apply, h]

theorem right_act (w : Vertex) (i j k : Fin 3) :
    rightBond w.bond *ᵥ ket i j k = w.act (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [Vertex.bond, Vertex.act, ket_apply, h]

end Vertex

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin
