module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinVertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Motzkin bond in elementary spin variables
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin

open Lean4QIntegrability.SpinOneNearestNeighbor
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (Two splitBond split_entry)

noncomputable section

def density (r q a b c h : ℝ) : Vertex :=
  let Z : Fin 3 → ℂ := ![1,0,-1]
  let W : Fin 3 → ℂ := ![1,-2,1]
  ⟨fun i j => (a : ℂ) * Z i * Z j + b * (Z i * W j - W i * Z j) +
    c * W i * W j + h / 2 * (W i + W j), r, q⟩

theorem standard (p : Parameters) {r q a b c h : ℝ}
    (hK : p.K = orientedBlocks (r / 2 + q / 4) (r / 2 - q / 4) (-q / 4) a 0 b c)
    (hv : p.v = diagonalField 0 h) :
    splitBond p = (density r q a b c h).bond := by
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s u
  rw [split_entry, hK, hv, bondCoeff_rows, spinEntry_table]
  simp only [Vertex.bond, Matrix.of_apply]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, realBlocks, orientedBlocks, diagonalField, Matrix.diagonal_apply] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [density, Vertex.act] <;> ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring


end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin
