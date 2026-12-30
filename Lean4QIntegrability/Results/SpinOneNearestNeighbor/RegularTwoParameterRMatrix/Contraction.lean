module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Temperley
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Columns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# A weighted spin-one contraction

The vector on 02, 11 and 20 has coefficients a, b, c. The contraction
uses its transpose. The two sandwich rules hold whenever ac = b² = 1.
For real coefficients the operator is Hermitian.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Contraction

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open Columns
open scoped Matrix Matrix.Norms.Operator

noncomputable section

def coeff (a b c : ℂ) : Fin 3 → Fin 3 → ℂ
  | 0, 2 => a
  | 1, 1 => b
  | 2, 0 => c
  | _, _ => 0

def act (a b c : ℂ) {X : Type} [Add X] [SMul ℂ X]
    (f : Fin 3 → Fin 3 → X) (i j : Fin 3) : X :=
  coeff a b c i j • (a • f 0 2 + b • f 1 1 + c • f 2 0)

def matrix (a b c : ℂ) : Bond :=
  Matrix.of fun s t =>
    act a b c (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (t 0) (t 1)

def loop (a b c : ℂ) := a ^ 2 + b ^ 2 + c ^ 2

def factor (a b c : ℂ) : Fin 3 → ℂ
  | 0 => (a * c) ^ 2
  | 1 => (b ^ 2) ^ 2
  | 2 => (a * c) ^ 2

variable (a b c : ℂ)

theorem on_pair (i j : Fin 3) :
    matrix a b c *ᵥ pair i j = act a b c pair i j := by
  funext s
  conv_lhs => rw [pair, Matrix.mulVec_single_one, Matrix.col_apply]
  simp [matrix, act, pair_apply]

theorem left (i j k : Fin 3) :
    leftBond (matrix a b c) *ᵥ ket i j k = act a b c (fun u v => ket u v k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  by_cases h : s 2 = k <;> simp [matrix, act, ket_apply, h]

theorem right (i j k : Fin 3) :
    rightBond (matrix a b c) *ᵥ ket i j k = act a b c (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  by_cases h : s 0 = i <;> simp [matrix, act, ket_apply, h]

theorem square : matrix a b c * matrix a b c = loop a b c • matrix a b c := by
  apply pair_ext
  intro i j
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_add, on_pair, act, coeff, loop]
  module

theorem sandwich_left (i j k : Fin 3) :
    (leftBond (matrix a b c) * rightBond (matrix a b c) * leftBond (matrix a b c)) *ᵥ ket i j k =
    factor a b c k • (leftBond (matrix a b c) *ᵥ ket i j k) := by
  revert k
  apply all_three <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, left, right,
      act, factor, coeff, zero_smul, Matrix.mulVec_zero] <;> module

theorem sandwich_right (i j k : Fin 3) :
    (rightBond (matrix a b c) * leftBond (matrix a b c) * rightBond (matrix a b c)) *ᵥ ket i j k =
    factor a b c i • (rightBond (matrix a b c) *ᵥ ket i j k) := by
  revert i
  apply all_three <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, left, right,
      act, factor, coeff, zero_smul, Matrix.mulVec_zero] <;> module

theorem neighbors (hac : a * c = 1) (hb : b ^ 2 = 1) :
    TL.Neighbors (rightBond (matrix a b c)) (leftBond (matrix a b c)) (loop a b c) 1 := by
  have e (i : Fin 3) : factor a b c i = 1 := by fin_cases i <;> simp [factor, hac, hb]
  constructor
  · rw [rightBond, ← Op.embed_mul, square, Op.embed_smul]
  · rw [leftBond, ← Op.embed_mul, square, Op.embed_smul]
  · rw [one_smul]
    apply triple_ext
    intro i j k
    rw [sandwich_right, e, one_smul]
  · rw [one_smul]
    apply triple_ext
    intro i j k
    rw [sandwich_left, e, one_smul]

theorem embed (k d z : ℂ) (e : Fin 2 ↪ Fin 3) :
    Op.embed e (TL.gate k d (matrix a b c) z) =
    TL.gate k d (Op.embed e (matrix a b c)) z := by
  simp only [TL.gate, Op.embed_add, Op.embed_smul, Op.embed_one]

theorem exists_solution (hac : a * c = 1) (hb : b ^ 2 = 1) :
    ∃ M : ℂ → Bond, Solution M (matrix a b c + (-(loop a b c / 2)) • (1 : Bond)) := by
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq ((loop a b c / 2) ^ 2 - 1)
    (by decide : 0 < 2)
  refine ⟨TL.gate k (loop a b c) (matrix a b c),
    TL.analytic _ _ _, TL.gate_zero _ _ _, ?_, TL.tangent _ _ _⟩
  intro x y
  simp only [leftBond, rightBond, embed]
  exact TL.braid (neighbors a b c hac hb) hk x y

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Contraction
