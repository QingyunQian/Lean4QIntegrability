module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Bond
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! In the product basis the oriented exchange and a diagonal field preserve the sum
of the two magnetic quantum numbers. The five sectors have sizes 1, 2, 3, 2, 1. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor

noncomputable section

/-- Entries in the order (+, 0, −). The first seven arguments are the oriented
exchange coefficients, followed by the field and the gradient coefficient. -/
@[expose] public def blockEntries (a b c d e f l h g : ℂ) (i j k m : Fin 3) : ℂ :=
  match i, j, k, m with
  | 0, 0, 0, 0 | 2, 2, 2, 2 => d + h + l
  | 0, 1, 0, 1 | 1, 2, 1, 2 => -2 * f + g - h / 2 - 2 * l
  | 1, 0, 1, 0 | 2, 1, 2, 1 => 2 * f - g - h / 2 - 2 * l
  | 0, 1, 1, 0 | 1, 0, 0, 1 | 1, 2, 2, 1 | 2, 1, 1, 2 => a + b
  | 0, 2, 0, 2 => -d + 2 * f + 2 * g + h + l
  | 2, 0, 2, 0 => -d - 2 * f - 2 * g + h + l
  | 1, 1, 1, 1 => -2 * h + 4 * l
  | 0, 2, 1, 1 | 1, 1, 0, 2 => a - b - 2 * c
  | 1, 1, 2, 0 | 2, 0, 1, 1 => a - b + 2 * c
  | 0, 2, 2, 0 | 2, 0, 0, 2 => 2 * e
  | _, _, _, _ => 0

private def table (s : ℂ) : Fin 8 → Spin.Mat 2 :=
  ![!![0, s, 0; s, 0, s; 0, s, 0],
    !![0, -Complex.I * s, 0; Complex.I * s, 0, -Complex.I * s; 0, Complex.I * s, 0],
    !![1, 0, 0; 0, 0, 0; 0, 0, -1],
    !![0, 0, 1; 0, 0, 0; 1, 0, 0],
    !![1, 0, 0; 0, -2, 0; 0, 0, 1],
    !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0],
    !![0, -Complex.I * s, 0; Complex.I * s, 0, Complex.I * s; 0, -Complex.I * s, 0],
    !![0, s, 0; s, 0, -s; 0, -s, 0]]

private def halfRoot : ℂ := (Real.sqrt 2 : ℂ) / 2

private theorem halfRoot_sq : halfRoot ^ 2 = 1 / 2 := by
  unfold halfRoot
  rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

set_option maxHeartbeats 400000 in
-- Evaluate all entries of the eight spin matrices, including both anticommutators.
private theorem generator_table : generator = table halfRoot := by
  funext a
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [generator, table, halfRoot, Spin.sz, Spin.sy, Spin.sx, Spin.lowering_apply,
        Spin.raising, Spin.Level, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_succ] <;> ring

private def raw (a b c d e f l h g : ℂ) (i j k m : Fin 3) : ℂ :=
  let t (s r : Fin 8) := generator s i k * generator r j m
  a * (t 0 0 + t 1 1) + b * (t 6 6 + t 7 7) +
    c * (t 0 7 + t 1 6 - t 7 0 - t 6 1) + d * t 2 2 + e * (t 3 3 + t 5 5) +
    f * (t 2 4 - t 4 2) + l * t 4 4 +
    h / 2 * (generator 4 i k * (1 : Spin.Mat 2) j m +
      (1 : Spin.Mat 2) i k * generator 4 j m) +
    g * (generator 2 i k * (1 : Spin.Mat 2) j m -
      (1 : Spin.Mat 2) i k * generator 2 j m)

set_option maxHeartbeats 600000 in
-- Expand both finite sums of the exchange and collect the fourteen nonzero coefficients.
private theorem gauged_raw {p : Parameters} {a b c d e f l h : ℝ}
    (hk : p.K = orientedBlocks a b c d e f l) (hv : p.v = diagonalField 0 h)
    (g : ℂ) (x y : Fin 2 → Fin 3) :
    gauged p g x y = raw a b c d e f l h g (x 0) (x 1) (y 0) (y 1) := by
  simp [gauged, bondDensity, potential, hk, hv, orientedBlocks, realBlocks,
    diagonalField, Fin.sum_univ_eight, Op.site, Function.update, Fin.prod_univ_two,
    Matrix.smul_apply, raw, show Spin.sz 2 = generator 2 from rfl]
  ring

/-- Read the eight local generators in one row indexed by a pair of levels. -/
private def transition (i k : Fin 3) : Fin 8 → ℂ :=
  let s := halfRoot
  let t := Complex.I * s
  match i, k with
  | 0, 0 => ![0, 0, 1, 0, 1, 0, 0, 0]
  | 0, 1 => ![s, -t, 0, 0, 0, 0, -t, s]
  | 0, 2 => ![0, 0, 0, 1, 0, -Complex.I, 0, 0]
  | 1, 0 => ![s, t, 0, 0, 0, 0, t, s]
  | 1, 1 => ![0, 0, 0, 0, -2, 0, 0, 0]
  | 1, 2 => ![s, -t, 0, 0, 0, 0, t, -s]
  | 2, 0 => ![0, 0, 0, 1, 0, Complex.I, 0, 0]
  | 2, 1 => ![s, t, 0, 0, 0, 0, -t, -s]
  | 2, 2 => ![0, 0, -1, 0, 1, 0, 0, 0]

private theorem generator_transition (i k : Fin 3) (a : Fin 8) :
    generator a i k = transition i k a := by
  rw [generator_table]
  fin_cases i <;> fin_cases k <;> fin_cases a <;> simp [table, transition]

set_option maxHeartbeats 1600000 in
-- Reduce the 81 products of transitions and normalize the remaining coefficients.
private theorem raw_block (a b c d e f l h g : ℂ) (i j k m : Fin 3) :
    raw a b c d e f l h g i j k m = blockEntries a b c d e f l h g i j k m := by
  simp only [raw, generator_transition, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    simp [transition, blockEntries] <;>
    ring_nf <;> norm_num [halfRoot_sq, Complex.I_sq] <;> ring

public theorem gauged_entries {p : Parameters} {a b c d e f l h : ℝ}
    (hk : p.K = orientedBlocks a b c d e f l) (hv : p.v = diagonalField 0 h)
    (g : ℂ) (x y : Fin 2 → Fin 3) :
    gauged p g x y = blockEntries a b c d e f l h g (x 0) (x 1) (y 0) (y 1) :=
  (gauged_raw hk hv g x y).trans (raw_block ..)

end
end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
