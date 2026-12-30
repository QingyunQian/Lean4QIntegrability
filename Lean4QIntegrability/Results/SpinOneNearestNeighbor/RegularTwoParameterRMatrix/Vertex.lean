module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# The spin-reversal invariant nineteen-vertex matrix

The nine basis columns split into sectors of sizes 1, 2, 3, 2, 1. The
coefficient l is the diagonal amplitude in both two-dimensional sectors.
Removing l times the identity reproduces the six-parameter axial basis.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (Two)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix

noncomputable section

structure Vertex where
  a : ℂ
  b : ℂ
  d : ℂ
  r : ℂ
  q : ℂ
  e : ℂ
  l : ℂ

namespace Vertex

def matrix (A : Vertex) : Two :=
  A.l • (1 : Two) + (Weights.mk (A.a - A.l) (A.b - A.l) (A.d - A.l) A.r A.q A.e).bond

def act (A : Vertex) (v : Fin 3 → Fin 3 → State) : Fin 3 → Fin 3 → State
  | 0, 0 => A.a • v 0 0
  | 0, 1 => A.l • v 0 1 + A.r • v 1 0
  | 0, 2 => A.b • v 0 2 + A.q • v 1 1 + A.e • v 2 0
  | 1, 0 => A.r • v 0 1 + A.l • v 1 0
  | 1, 1 => A.q • v 0 2 + A.d • v 1 1 + A.q • v 2 0
  | 1, 2 => A.l • v 1 2 + A.r • v 2 1
  | 2, 0 => A.e • v 0 2 + A.q • v 1 1 + A.b • v 2 0
  | 2, 1 => A.r • v 1 2 + A.l • v 2 1
  | 2, 2 => A.a • v 2 2

theorem left (A : Vertex) (i j k : Fin 3) :
    leftBond A.matrix *ᵥ ket i j k = A.act (fun x y => ket x y k) i j := by
  have shift (M : Two) : leftBond (A.l • (1 : Two) + M) = A.l • 1 + leftBond M := by
    rw [leftBond, leftBond, Op.embed_add, Op.embed_smul, Op.embed_one]
  rw [matrix, shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, left_act]
  revert i j
  apply all_three <;> apply all_three <;> simp only [act, Weights.act] <;> module

theorem right (A : Vertex) (i j k : Fin 3) :
    rightBond A.matrix *ᵥ ket i j k = A.act (ket i) j k := by
  have shift (M : Two) : rightBond (A.l • (1 : Two) + M) = A.l • 1 + rightBond M := by
    rw [rightBond, rightBond, Op.embed_add, Op.embed_smul, Op.embed_one]
  rw [matrix, shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, right_act]
  revert j k
  apply all_three <;> apply all_three <;> simp only [act, Weights.act] <;> module

end Vertex

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
