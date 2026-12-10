import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∃ i j : Fin 3, p.J i j ≠ p.J j i) ∧ (∀ i j k l : Fin 3, p.J i k * p.J j l = p.J i l * p.J j k) ∧ ((∃ i : Fin 3, p.J i 0 * p.b 0 + p.J i 1 * p.b 1 + p.J i 2 * p.b 2 ≠ 0) ∨ (∃ i : Fin 3, p.J 0 i * p.b 0 + p.J 1 i * p.b 1 + p.J 2 i * p.b 2 ≠ 0))

theorem equivalent (p : Parameters) :
    chiralRankOneInPlaneField p ↔ reference p := by
  have rankEq (hne : ¬ p.J.IsSymm) : p.J.rank = 1 ↔ p.J.rank ≤ 1 := by
    have pos : 0 < p.J.rank := by
      apply rank_pos_iff_entry.mpr
      by_contra! h
      have zero : p.J = 0 := Matrix.ext h
      exact hne (zero ▸ Matrix.isSymm_zero)
    omega
  unfold chiralRankOneInPlaneField nonsymmetricExchange symmetricExchange reference
  have fs : (¬ p.J.IsSymm) ↔ ∃ i j, p.J i j ≠ p.J j i := by
    rw [symmetric_iff_entries]; push Not; rfl
  have fld (A : Matrix (Fin 3) (Fin 3) ℝ) :
      A.mulVec p.b ≠ 0 ↔ ∃ i, A i 0 * p.b 0 + A i 1 * p.b 1 + A i 2 * p.b 2 ≠ 0 := by
    simp [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  by_cases h : p.J.IsSymm
  · simp [h, (not_congr fs).mp (not_not.mpr h)]
  · rw [rankEq h, rank_le_one_iff_minors, fs, fld, fld]
    rfl

end ReviewChecks
