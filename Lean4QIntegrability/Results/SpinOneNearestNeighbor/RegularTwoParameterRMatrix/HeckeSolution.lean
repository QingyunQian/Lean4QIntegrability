module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Exponential Baxterization of the signed Hecke matrix -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Spectral

noncomputable section

theorem spectral {M : Type} [Ring M] [Algebra ℂ M] (X Y : M) (d : ℂ)
    (xx : X * X = 1 + d • X) (yy : Y * Y = 1 + d • Y) (rel : X * Y * X = Y * X * Y)
    (z w : ℂ) :
    TL.gate (d / 2) d X z * TL.gate (d / 2) d Y (z + w) * TL.gate (d / 2) d X w =
    TL.gate (d / 2) d Y w * TL.gate (d / 2) d X (z + w) * TL.gate (d / 2) d Y z := by
  let k := d / 2
  have h₁ : F k (-k) (z + w) = F k (-k) z * F k (-k) w := by
    simp only [F, C_add, S_add]
    ring
  have h₂ : S k (z + w) = F k (-k) z * S k w + S k z * F k (-k) w + d * S k z * S k w := by
    simp only [k, F, S_add]
    ring
  unfold TL.gate
  rw [h₁, h₂]
  simp only [k, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, xx, yy, rel]
  module

variable {a b c d s : ℂ}

def R (a b c d s : ℂ) := TL.gate (d / 2) d (matrix a b c d s)

def start (a b c d s : ℂ) : Bond := matrix a b c d s + (-(d / 2)) • (1 : Bond)

theorem embedded_square (h : Weights a b c d s) (e : Fin 2 ↪ Fin 3) :
    Op.embed e (matrix a b c d s) * Op.embed e (matrix a b c d s) =
    1 + d • Op.embed e (matrix a b c d s) := by
  rw [← Op.embed_mul, square a b c d s h, Op.embed_add, Op.embed_smul, Op.embed_one]

theorem solution (h : Weights a b c d s) : Solution (R a b c d s) (start a b c d s) where
  analytic := TL.analytic _ _ _
  regular := TL.gate_zero _ _ _
  tangent := TL.tangent _ _ _
  braid z w := by
    have hh := spectral (rightBond (matrix a b c d s)) (leftBond (matrix a b c d s)) d
      (embedded_square h _) (embedded_square h _) (constant_braid _ _ _ _ _ h) z w
    simp only [R, TL.gate, leftBond, rightBond, Op.embed_add, Op.embed_smul, Op.embed_one]
    exact hh

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Hecke
