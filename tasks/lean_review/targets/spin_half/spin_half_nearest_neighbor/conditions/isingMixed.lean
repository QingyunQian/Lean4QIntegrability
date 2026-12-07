import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.Tactic.LinearCombination

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ ∃ k : Fin 3, (∀ j : Fin 3, ∃ a : ℝ, ∀ i : Fin 3, p.J i j = a * p.J i k) ∧ (¬ ∃ a : ℝ, ∀ i : Fin 3, p.b i = a * p.J i k) ∧ p.b 0 * p.J 0 k + p.b 1 * p.J 1 k + p.b 2 * p.J 2 k ≠ 0

private theorem pivotPerp (p : Parameters) (k : Fin 3)
    (span : ∀ j, ∃ t : ℝ, ∀ i, p.J i j = t * p.J i k) :
    fieldPerpImage p ↔ p.b 0 * p.J 0 k + p.b 1 * p.J 1 k + p.b 2 * p.J 2 k = 0 := by
  rw [fieldPerpImage_iff_columns]
  refine ⟨fun h => h k, fun h j => ?_⟩
  obtain ⟨t, ht⟩ := span j
  rw [ht 0, ht 1, ht 2]
  linear_combination t * h

theorem equivalent (p : Parameters) : isingMixed p ↔ reference p := by
  unfold isingMixed symmetricExchange reference
  rw [symmetric_iff_entries]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r, out, perp⟩
    obtain ⟨i, k, h⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
    have pivot := fun a b => rank_le_one_iff_minors.mp r.le i a k b
    have outer := eq_outer_of_pivot h pivot
    have span : ∀ j, ∃ t : ℝ, ∀ a, p.J a j = t * p.J a k := by
      intro j
      refine ⟨p.J i j / p.J i k, fun a => ?_⟩
      simpa [Matrix.vecMulVec, mul_comm] using congrFun (congrFun outer a) j
    exact ⟨k, span, out ∘ (fieldInImage_iff_pivot p h pivot).mpr, perp ∘ (pivotPerp p k span).mpr⟩
  · rintro ⟨k, span, out, perp⟩
    obtain ⟨i, h⟩ : ∃ i, p.J i k ≠ 0 := by
      by_contra! hz
      simp [hz] at perp
    have hperp := pivotPerp p k span
    choose t ht using span
    have outer : p.J = Matrix.vecMulVec (fun a => p.J a k) t :=
      Matrix.ext fun a j => (ht j a).trans (mul_comm _ _)
    have le : p.J.rank ≤ 1 := by rw [outer]; exact Matrix.rank_vecMulVec_le _ _
    have pos := rank_pos_iff_entry.mpr ⟨i, k, h⟩
    have pivot := fun a b => rank_le_one_iff_minors.mp le i a k b
    exact ⟨by omega, out ∘ (fieldInImage_iff_pivot p h pivot).mp, perp ∘ hperp.mp⟩

end ReviewChecks
