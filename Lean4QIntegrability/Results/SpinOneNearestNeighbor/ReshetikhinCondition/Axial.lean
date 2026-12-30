module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.SplitBond
import Mathlib.Tactic.FinCases

/-!
# A six-parameter form of the real axial spin-one bonds

Subtract the common diagonal entry at `01, 10, 12, 21`. In the remaining matrix,
`a, b, d` are the diagonal entries at `00, 02, 11`, respectively. The other three
coefficients act within the subspaces of fixed total magnetization.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open scoped Matrix

noncomputable section

structure Weights where
  a : ℂ
  b : ℂ
  d : ℂ
  r : ℂ
  q : ℂ
  e : ℂ

namespace Weights

/-- Column action on a family of basis vectors, also usable with scalar entries. -/
def act (w : Weights) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => w.a • v 0 0
  | 0, 1 => w.r • v 1 0
  | 0, 2 => w.b • v 0 2 + w.q • v 1 1 + w.e • v 2 0
  | 1, 0 => w.r • v 0 1
  | 1, 1 => w.q • v 0 2 + w.d • v 1 1 + w.q • v 2 0
  | 1, 2 => w.r • v 2 1
  | 2, 0 => w.e • v 0 2 + w.q • v 1 1 + w.b • v 2 0
  | 2, 1 => w.r • v 1 2
  | 2, 2 => w.a • v 2 2

def bond (w : Weights) : Two :=
  Matrix.of fun s t =>
    w.act (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (t 0) (t 1)

/-- Two-site witness in the same symmetry class and with the same scalar convention. -/
def witness (w : Weights) : Weights :=
  let ⟨a, b, d, r, q, e⟩ := w
  ⟨2 * a * r ^ 2,
   2 * ((b - a) * e ^ 2 + a * (r ^ 2 - q ^ 2)),
   2 * ((a + b) * q ^ 2 + d * r ^ 2),
   r * (a ^ 2 + r ^ 2),
   q * (a ^ 2 + a * (b - d - e) + 2 * b * e + r ^ 2),
   e * ((a - b) ^ 2 + e ^ 2) + (e - a - b) * q ^ 2⟩

/-- The nine scalar factors left by the three-site identity. -/
def p₁ (w : Weights) := (2 * w.a + w.b + w.d - w.e) * w.q * w.r
def p₂ (w : Weights) := ((2 * w.a + w.b - w.d - w.e) * w.e + w.q ^ 2 - 2 * w.r ^ 2) * w.q
def p₃ (w : Weights) :=
  (w.a ^ 2 + w.a * (w.b - w.d - 3 * w.e) + w.b * (w.d + 3 * w.e - 2 * w.b) -
    w.e ^ 2 - w.q ^ 2 + 2 * w.r ^ 2) * w.q
def p₄ (w : Weights) := (w.a ^ 2 - w.d ^ 2) * w.r
def p₅ (w : Weights) := (w.a ^ 2 - w.b ^ 2 - w.e ^ 2 + w.q ^ 2) * w.r
def p₆ (w : Weights) := (2 * w.b * w.e - w.q ^ 2) * w.r
def p₇ (w : Weights) := (w.a - w.b) * (w.e ^ 2 - w.r ^ 2) + (w.a + w.d) * w.q ^ 2
def p₈ (w : Weights) :=
  (w.a ^ 2 + w.a * (w.b - w.d - w.e) + w.b * (w.d + 2 * w.e) +
    w.d * (w.e - 2 * w.d) - 2 * w.q ^ 2 + 2 * w.r ^ 2) * w.q
def p₉ (w : Weights) :=
  w.e * ((w.a - w.b) ^ 2 + w.e ^ 2 - 2 * w.r ^ 2) + (w.e - w.a - w.b - 2 * w.d) * w.q ^ 2

def Vanish (w : Weights) : Prop :=
  w.p₁ = 0 ∧ w.p₂ = 0 ∧ w.p₃ = 0 ∧ w.p₄ = 0 ∧ w.p₅ = 0 ∧ w.p₆ = 0 ∧ w.p₇ = 0 ∧
  w.p₈ = 0 ∧ w.p₉ = 0

def residual (w : Weights) : Three :=
  ⁅leftBond w.bond + rightBond w.bond, ⁅leftBond w.bond, rightBond w.bond⁆⁆ -
    (rightBond w.witness.bond - leftBond w.witness.bond)

end Weights

abbrev State := (Fin 3 → Fin 3) → ℂ
def ket (i j k : Fin 3) : State := Pi.single ![i, j, k] 1

theorem ket_apply (i j k : Fin 3) (s : Fin 3 → Fin 3) :
    ket i j k s = if s 0 = i ∧ s 1 = j ∧ s 2 = k then 1 else 0 := by
  have h : s = ![i, j, k] ↔ s 0 = i ∧ s 1 = j ∧ s 2 = k := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨hi, hj, hk⟩
      funext a
      fin_cases a <;> assumption
  simp only [ket, Pi.single_apply, h]

theorem all_three {p : Fin 3 → Prop} (h₀ : p 0) (h₁ : p 1) (h₂ : p 2) (i : Fin 3) :
    p i := by
  fin_cases i <;> assumption

theorem left_act (w : Weights) (i j k : Fin 3) :
    leftBond w.bond *ᵥ ket i j k = w.act (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [Weights.bond, Weights.act, ket_apply, h]

theorem right_act (w : Weights) (i j k : Fin 3) :
    rightBond w.bond *ᵥ ket i j k = w.act (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [Weights.bond, Weights.act, ket_apply, h]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
