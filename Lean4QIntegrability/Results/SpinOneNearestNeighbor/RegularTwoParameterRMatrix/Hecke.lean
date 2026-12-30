module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Temperley
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Columns
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# A Hecke braid with signs on three levels

A pair of unequal colors is exchanged. The ordered pair with decreasing
labels also has a diagonal contribution d. The diagonal entry for each
equal pair satisfies the same quadratic polynomial, with no requirement
that the three choices agree. Neighboring colors can exchange with sign s.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open Columns
open scoped Matrix

noncomputable section

def act (a b c d s : ℂ) {X : Type} [Add X] [SMul ℂ X]
    (f : Fin 3 → Fin 3 → X) : Fin 3 → Fin 3 → X
  | 0, 0 => a • f 0 0
  | 0, 1 => s • f 1 0
  | 0, 2 => f 2 0
  | 1, 0 => s • f 0 1 + d • f 1 0
  | 1, 1 => b • f 1 1
  | 1, 2 => s • f 2 1
  | 2, 0 => f 0 2 + d • f 2 0
  | 2, 1 => s • f 1 2 + d • f 2 1
  | 2, 2 => c • f 2 2

def matrix (a b c d s : ℂ) : Bond :=
  Matrix.of fun t u =>
    act a b c d s (fun i j => if t 0 = i ∧ t 1 = j then (1 : ℂ) else 0) (u 0) (u 1)

structure Weights (a b c d s : ℂ) : Prop where
  zero : a ^ 2 = 1 + d * a
  one : b ^ 2 = 1 + d * b
  two : c ^ 2 = 1 + d * c
  sign : s ^ 2 = 1

variable (a b c d s : ℂ)

theorem on_pair (i j : Fin 3) :
    matrix a b c d s *ᵥ pair i j = act a b c d s pair i j := by
  funext t
  conv_lhs => rw [pair, Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [matrix, Matrix.of_apply]
  revert i j
  apply all_three <;> apply all_three <;> simp [act, pair_apply]

theorem left (i j k : Fin 3) :
    leftBond (matrix a b c d s) *ᵥ ket i j k = act a b c d s (fun u v => ket u v k) i j := by
  funext t
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  revert i j
  apply all_three <;> apply all_three <;> by_cases h : t 2 = k <;>
    simp [matrix, act, ket_apply, h]

theorem right (i j k : Fin 3) :
    rightBond (matrix a b c d s) *ᵥ ket i j k = act a b c d s (ket i) j k := by
  funext t
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  revert j k
  apply all_three <;> apply all_three <;> by_cases h : t 0 = i <;>
    simp [matrix, act, ket_apply, h]

theorem square (h : Weights a b c d s) :
    matrix a b c d s * matrix a b c d s = 1 + d • matrix a b c d s := by
  have e₀ := h.zero
  have e₁ := h.one
  have e₂ := h.two
  have e₃ := h.sign
  apply pair_ext
  apply all_three <;> apply all_three <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_add, on_pair, act] <;> match_scalars <;> ring_nf
  all_goals simp only [e₀, e₁, e₂, e₃]
  all_goals ring

theorem constant_braid (h : Weights a b c d s) :
    rightBond (matrix a b c d s) * leftBond (matrix a b c d s) * rightBond (matrix a b c d s) =
    leftBond (matrix a b c d s) * rightBond (matrix a b c d s) * leftBond (matrix a b c d s) := by
  have e₀ := h.zero
  have e₁ := h.one
  have e₂ := h.two
  have e₃ := h.sign
  apply triple_ext
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, left, right,
      act] <;> match_scalars <;> ring_nf
  all_goals (simp only [e₀, e₁, e₂, e₃]; ring)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke
