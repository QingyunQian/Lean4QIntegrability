module

public import Lean4QIntegrability.Core.Blockade.WordBasis
public import Lean4QIntegrability.Core.Blockade.WordFlip
public import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ring

/-! # Local coefficient equations for the PXP commutator -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Function

variable {L : ℕ}

variable [NeZero L]

theorem adjacentNumbers_symm (i : Fin L) (u v : Bits L) :
    adjacentNumbers i u v = adjacentNumbers i v u := by
  ext j
  rw [mem_adjacentNumbers, mem_adjacentNumbers]
  exact and_congr_right' and_comm

/-- The coefficient at a fixed legal word uses at most two source
coefficients for each physical flip. -/
theorem wordCoeff_flip_lie (hl : 2 ≤ L) (i : Fin L) (Q : Phys .periodic L)
    (U V : Basis .periodic L) :
    wordCoeff U V ⁅flip .periodic i, Q⁆ = flipCoeff i (atomCoeffs Q) U.val V.val := by
  rw [Ring.lie_def, map_sub, ← wordCoeff_transpose V U (Q * flip .periodic i),
    Matrix.transpose_mul, flip_transpose]
  by_cases hu : U.val i = 1
  · by_cases hv : V.val i = 1
    · simp only [wordCoeff_flip_mul_11 hu hv, wordCoeff_flip_mul_11 hv hu,
        atomCoeffs_transpose, flipCoeff, hu, hv, ite_true]
      ring
    · have hv0 : V.val i = 0 := by omega
      simp only [wordCoeff_flip_mul_10 hu hv0, wordCoeff_flip_mul_01 hl hv0 hu,
        atomCoeffs_transpose, flipCoeff, ite_eq_left hu, ite_eq_right hv]
      split <;> ring
  · have hu0 : U.val i = 0 := by omega
    by_cases hv : V.val i = 1
    · simp only [wordCoeff_flip_mul_01 hl hu0 hv, wordCoeff_flip_mul_10 hv hu0,
        atomCoeffs_transpose, flipCoeff, ite_eq_right hu, ite_eq_left hv]
      split <;> ring
    · have hv0 : V.val i = 0 := by omega
      simp only [wordCoeff_flip_mul_00 hl hu0 hv0, wordCoeff_flip_mul_00 hl hv0 hu0,
        atomCoeffs_transpose, adjacentNumbers_symm i V.val U.val,
        flipCoeff, ite_eq_right hu, ite_eq_right hv, mul_sub]

/-- The coefficient form of the whole PXP commutator, without assuming a
translation-invariant or a Hermitian operator. -/
theorem wordCoeff_pxp_lie (hl : 2 ≤ L) (Q : Phys .periodic L)
    (U V : Basis .periodic L) :
    wordCoeff U V ⁅pxp .periodic L, Q⁆ = ∑ i, flipCoeff i (atomCoeffs Q) U.val V.val := by
  simp only [pxp, Ring.lie_def, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, map_sum]
  exact Finset.sum_congr rfl fun i _ => wordCoeff_flip_lie hl i Q U V

/-- Necessary local equations for any complex conserved matrix. -/
theorem sum_flipCoeff_eq_zero (hl : 2 ≤ L) {Q : Phys .periodic L}
    (comm : Commute (pxp .periodic L) Q) (U V : Basis .periodic L) :
    ∑ i, flipCoeff i (atomCoeffs Q) U.val V.val = 0 := by
  rw [← wordCoeff_pxp_lie hl, Ring.lie_def, comm.eq, sub_self, map_zero]

/-- The local equations are also sufficient, by uniqueness of the word coefficients. -/
theorem commute_pxp_iff_flipCoeff (hl : 2 ≤ L) (Q : Phys .periodic L) :
    Commute (pxp .periodic L) Q ↔
      ∀ U V : Basis .periodic L, ∑ i, flipCoeff i (atomCoeffs Q) U.val V.val = 0 := by
  refine ⟨fun h => sum_flipCoeff_eq_zero hl h, fun zero => ?_⟩
  change pxp .periodic L * Q = Q * pxp .periodic L
  apply wordCoeff_ext
  intro U V
  rw [← sub_eq_zero, ← map_sub, ← Ring.lie_def, wordCoeff_pxp_lie hl, zero]

end
end Lean4QIntegrability.Blockade
