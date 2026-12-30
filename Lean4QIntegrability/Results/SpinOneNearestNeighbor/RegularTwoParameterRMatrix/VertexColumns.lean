module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Vertex
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Three-site expansion for the nineteen-vertex braid

Expand `R_A L_B R_C - L_C R_B L_A` on the 27 basis triples in lexicographic order.
For each output triple, collect the coefficient of each product `A.i * B.j * C.k`.
Discard zero coefficients and keep the first representative of each orbit under
overall sign and exchange of `A` and `C`. This leaves 108 potentially nonzero entries.
Interchanging the first and last spectral arguments and removing signs
reduces them to 17 expressions. Lean checks the full expansion below.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Vertex

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix

noncomputable section

def f01 (A B C : Vertex) : ℂ :=
  A.l * B.a * C.l + A.r * B.l * C.r - A.a * B.l * C.a

def f02 (A B C : Vertex) : ℂ :=
  A.l * B.l * C.r + A.r * B.a * C.l - A.a * B.r * C.l

def f03 (A B C : Vertex) : ℂ :=
  A.b * B.a * C.b + A.e * B.b * C.e + A.q * B.l * C.q - A.a * B.b * C.a

def f04 (A B C : Vertex) : ℂ :=
  A.d * B.l * C.q + A.q * B.a * C.b + A.q * B.b * C.e - A.a * B.q * C.l

def f05 (A B C : Vertex) : ℂ :=
  A.b * B.b * C.e + A.e * B.a * C.b + A.q * B.l * C.q - A.a * B.e * C.b

def f06 (A B C : Vertex) : ℂ :=
  A.l * B.r * C.q + A.r * B.q * C.e - A.a * B.q * C.r

def f07 (A B C : Vertex) : ℂ :=
  A.l * B.q * C.e + A.r * B.r * C.q - A.a * B.e * C.q

def f08 (A B C : Vertex) : ℂ :=
  A.d * B.l * C.d + A.q * B.a * C.q + A.q * B.b * C.q - A.l * B.d * C.l - A.r * B.l * C.r

def f09 (A B C : Vertex) : ℂ :=
  A.b * B.b * C.q + A.e * B.a * C.q + A.q * B.l * C.d - A.l * B.q * C.b - A.r * B.r * C.q

def f10 (A B C : Vertex) : ℂ :=
  A.l * B.r * C.d + A.r * B.q * C.q - A.l * B.d * C.r - A.r * B.l * C.l

def f11 (A B C : Vertex) : ℂ :=
  A.l * B.b * C.r + A.r * B.l * C.l - A.l * B.r * C.b - A.r * B.q * C.q

def f12 (A B C : Vertex) : ℂ :=
  A.d * B.q * C.r + A.q * B.r * C.l - A.l * B.r * C.q - A.r * B.q * C.d

def f13 (A B C : Vertex) : ℂ :=
  A.e * B.r * C.l + A.q * B.q * C.r - A.r * B.e * C.l

def f14 (A B C : Vertex) : ℂ :=
  A.l * B.r * C.q + A.r * B.q * C.b - A.b * B.q * C.r - A.q * B.r * C.l

def f15 (A B C : Vertex) : ℂ :=
  A.l * B.b * C.l + A.r * B.l * C.r - A.b * B.l * C.b - A.e * B.l * C.e - A.q * B.d * C.q

def f16 (A B C : Vertex) : ℂ :=
  A.d * B.q * C.l + A.q * B.r * C.r - A.b * B.l * C.q - A.e * B.l * C.q - A.q * B.d * C.d

def f17 (A B C : Vertex) : ℂ :=
  A.l * B.e * C.l - A.b * B.l * C.e - A.e * B.l * C.b - A.q * B.d * C.q

structure Checks (A B C : Vertex) : Prop where
  h01 : f01 A B C = 0
  h02 : f02 A B C = 0
  h03 : f03 A B C = 0
  h04 : f04 A B C = 0
  h05 : f05 A B C = 0
  h06 : f06 A B C = 0
  h07 : f07 A B C = 0
  h08 : f08 A B C = 0
  h09 : f09 A B C = 0
  h10 : f10 A B C = 0
  h11 : f11 A B C = 0
  h12 : f12 A B C = 0
  h13 : f13 A B C = 0
  h14 : f14 A B C = 0
  h15 : f15 A B C = 0
  h16 : f16 A B C = 0
  h17 : f17 A B C = 0

private def expansion (A B C : Vertex) : Fin 3 → Fin 3 → Fin 3 → State
  | 0, 0, 1 => f01 A B C • ket 0 0 1 + f02 A B C • ket 0 1 0
  | 0, 0, 2 => f03 A B C • ket 0 0 2 + f04 A B C • ket 0 1 1 + f05 A B C • ket 0 2 0 +
      f06 A B C • ket 1 0 1 + f07 A B C • ket 1 1 0
  | 0, 1, 0 => f02 C B A • ket 0 0 1 - f02 A B C • ket 1 0 0
  | 0, 1, 1 => f04 C B A • ket 0 0 2 + f08 A B C • ket 0 1 1 + f09 A B C • ket 0 2 0 +
      f10 A B C • ket 1 0 1 - f07 A B C • ket 2 0 0
  | 0, 1, 2 => f11 A B C • ket 0 2 1 - f11 C B A • ket 1 0 2 + f12 A B C • ket 1 1 1 +
      f13 A B C • ket 1 2 0 - f13 C B A • ket 2 0 1
  | 0, 2, 0 => f05 C B A • ket 0 0 2 + f09 C B A • ket 0 1 1 + f14 A B C • ket 1 0 1 -
      f09 A B C • ket 1 1 0 - f05 A B C • ket 2 0 0
  | 0, 2, 1 => f11 C B A • ket 0 1 2 + f15 A B C • ket 0 2 1 + f16 A B C • ket 1 1 1 +
      f17 A B C • ket 2 0 1 - f13 A B C • ket 2 1 0
  | 0, 2, 2 => -(f03 A B C • ket 0 2 2) - f04 C B A • ket 1 1 2 - f06 C B A • ket 1 2 1 -
      f05 C B A • ket 2 0 2 - f07 C B A • ket 2 1 1
  | 1, 0, 0 => -(f02 C B A • ket 0 1 0) - f01 A B C • ket 1 0 0
  | 1, 0, 1 => f06 C B A • ket 0 0 2 + f10 C B A • ket 0 1 1 - f14 A B C • ket 0 2 0 -
      f10 A B C • ket 1 1 0 - f06 A B C • ket 2 0 0
  | 1, 0, 2 => -(f11 A B C • ket 0 1 2) - f15 A B C • ket 1 0 2 - f16 C B A • ket 1 1 1 -
      f17 A B C • ket 1 2 0 + f13 C B A • ket 2 1 0
  | 1, 1, 0 => f07 C B A • ket 0 0 2 - f09 C B A • ket 0 2 0 - f10 C B A • ket 1 0 1 -
      f08 A B C • ket 1 1 0 - f04 A B C • ket 2 0 0
  | 1, 1, 1 => -(f12 A B C • ket 0 1 2) + f16 C B A • ket 0 2 1 - f16 A B C • ket 1 0 2 -
      f16 A B C • ket 1 2 0 + f16 C B A • ket 2 0 1 - f12 A B C • ket 2 1 0
  | 1, 1, 2 => -(f04 A B C • ket 0 2 2) - f08 A B C • ket 1 1 2 - f10 C B A • ket 1 2 1 -
      f09 C B A • ket 2 0 2 + f07 C B A • ket 2 2 0
  | 1, 2, 0 => f13 C B A • ket 0 1 2 - f17 A B C • ket 1 0 2 - f16 C B A • ket 1 1 1 -
      f15 A B C • ket 1 2 0 - f11 A B C • ket 2 1 0
  | 1, 2, 1 => -(f06 A B C • ket 0 2 2) - f10 A B C • ket 1 1 2 - f14 A B C • ket 2 0 2 +
      f10 C B A • ket 2 1 1 + f06 C B A • ket 2 2 0
  | 1, 2, 2 => -(f01 A B C • ket 1 2 2) - f02 C B A • ket 2 1 2
  | 2, 0, 0 => -(f07 C B A • ket 0 1 1) - f05 C B A • ket 0 2 0 - f06 C B A • ket 1 0 1 -
      f04 C B A • ket 1 1 0 - f03 A B C • ket 2 0 0
  | 2, 0, 1 => -(f13 A B C • ket 0 1 2) + f17 A B C • ket 0 2 1 + f16 A B C • ket 1 1 1 +
      f15 A B C • ket 2 0 1 + f11 C B A • ket 2 1 0
  | 2, 0, 2 => -(f05 A B C • ket 0 2 2) - f09 A B C • ket 1 1 2 + f14 A B C • ket 1 2 1 +
      f09 C B A • ket 2 1 1 + f05 C B A • ket 2 2 0
  | 2, 1, 0 => -(f13 C B A • ket 0 2 1) + f13 A B C • ket 1 0 2 + f12 A B C • ket 1 1 1 -
      f11 C B A • ket 1 2 0 + f11 A B C • ket 2 0 1
  | 2, 1, 1 => -(f07 A B C • ket 0 2 2) + f10 A B C • ket 1 2 1 + f09 A B C • ket 2 0 2 +
      f08 A B C • ket 2 1 1 + f04 C B A • ket 2 2 0
  | 2, 1, 2 => -(f02 A B C • ket 1 2 2) + f02 C B A • ket 2 2 1
  | 2, 2, 0 => f07 A B C • ket 1 1 2 + f06 A B C • ket 1 2 1 + f05 A B C • ket 2 0 2 +
      f04 A B C • ket 2 1 1 + f03 A B C • ket 2 2 0
  | 2, 2, 1 => f02 A B C • ket 2 1 2 + f01 A B C • ket 2 2 1
  | _, _, _ => 0

private theorem columns (A B C : Vertex) (i j k : Fin 3) :
    (rightBond A.matrix * leftBond B.matrix * rightBond C.matrix -
      leftBond C.matrix * rightBond B.matrix * leftBond A.matrix) *ᵥ ket i j k =
    expansion A B C i j k := by
  revert i j k
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      left, right, act, expansion,
      f01, f02, f03, f04, f05, f06, f07, f08, f09, f10, f11, f12, f13, f14, f15, f16, f17] <;>
    module

theorem braid (A B C : Vertex) (f : Checks A B C) (g : Checks C B A) :
    rightBond A.matrix * leftBond B.matrix * rightBond C.matrix =
      leftBond C.matrix * rightBond B.matrix * leftBond A.matrix := by
  have e (i j k : Fin 3) : expansion A B C i j k = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [expansion, f.h01, f.h02, f.h03, f.h04, f.h05, f.h06, f.h07, f.h08, f.h09, f.h10,
        f.h11, f.h12, f.h13, f.h14, f.h15, f.h16, f.h17, g.h02, g.h04, g.h05, g.h06, g.h07,
        g.h09, g.h10, g.h11, g.h13, g.h16]
  apply sub_eq_zero.mp
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  have h := columns A B C (s 0) (s 1) (s 2)
  rw [e] at h
  simpa only [ket, hs, Matrix.zero_mulVec] using h

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Vertex
