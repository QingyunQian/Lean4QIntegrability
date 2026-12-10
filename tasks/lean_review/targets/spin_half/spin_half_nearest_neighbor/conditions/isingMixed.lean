import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.Tactic.LinearCombination

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (u : Fin 3 → ℝ) (c : ℝ), c ≠ 0 ∧ (∀ i j : Fin 3, p.J i j = c * u i * u j) ∧ (p.b 0 * u 0 + p.b 1 * u 1 + p.b 2 * u 2 ≠ 0) ∧ ¬ (∃ t : ℝ, ∀ i : Fin 3, p.b i = t * u i)

private theorem pivotPerp (p : Parameters) (k : Fin 3)
    (span : ∀ j, ∃ t : ℝ, ∀ i, p.J i j = t * p.J i k) :
    fieldPerpImage p ↔ p.b 0 * p.J 0 k + p.b 1 * p.J 1 k + p.b 2 * p.J 2 k = 0 := by
  rw [fieldPerpImage_iff_columns]
  refine ⟨fun h => h k, fun h j => ?_⟩
  obtain ⟨t, ht⟩ := span j
  rw [ht 0, ht 1, ht 2]
  linear_combination t * h

theorem equivalent (p : Parameters) : isingMixed p ↔ reference p := by
  constructor
  · rintro ⟨symm, rank, outside, notPerp⟩
    have sym := symmetric_iff_entries.mp symm
    have minors := rank_le_one_iff_minors.mp rank.le
    obtain ⟨i, j, nonzero⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
    have diag : p.J i i ≠ 0 := by
      intro zero
      have square := minors i j i j
      rw [zero, zero_mul, sym j i] at square
      exact mul_ne_zero nonzero nonzero square.symm
    have form (k l : Fin 3) : p.J k l = (p.J i i)⁻¹ * p.J k i * p.J l i := by
      have pivot := minors i k i l
      rw [sym i l] at pivot
      field_simp
      linarith only [pivot]
    have span (l : Fin 3) : ∃ t : ℝ, ∀ k, p.J k l = t * p.J k i :=
      ⟨(p.J i i)⁻¹ * p.J l i, fun k => by rw [form k l]; ring⟩
    exact ⟨fun k => p.J k i, (p.J i i)⁻¹, inv_ne_zero diag, form,
      notPerp ∘ (pivotPerp p i span).mpr,
      outside ∘ (fieldInImage_iff_pivot p diag (fun k l => minors i k i l)).mpr⟩
  · rintro ⟨u, c, nc, form, dotNe, outside⟩
    obtain ⟨k, nk⟩ : ∃ k, u k ≠ 0 := by
      by_contra! hz
      simp [hz] at dotNe
    have symm : symmetricExchange p := symmetric_iff_entries.mpr fun i j => by
      rw [form i j, form j i]
      ring
    have mat : p.J = Matrix.vecMulVec u (fun j => c * u j) := by
      ext i j
      change p.J i j = u i * (c * u j)
      rw [form i j]
      ring
    have le : p.J.rank ≤ 1 := by rw [mat]; exact Matrix.rank_vecMulVec_le _ _
    have nz : p.J k k ≠ 0 := by rw [form]; exact mul_ne_zero (mul_ne_zero nc nk) nk
    have pos := rank_pos_iff_entry.mpr ⟨k, k, nz⟩
    refine ⟨symm, by omega, ?_, ?_⟩
    · rintro ⟨v, eq⟩
      rw [mat, Matrix.vecMulVec_mulVec] at eq
      exact outside ⟨dotProduct (fun j => c * u j) v, fun i => by
        simpa [mul_comm] using (congrFun eq i).symm⟩
    · intro perp
      have col := (fieldPerpImage_iff_columns p).mp perp k
      rw [form 0 k, form 1 k, form 2 k] at col
      have zero : (c * u k) * (p.b 0 * u 0 + p.b 1 * u 1 + p.b 2 * u 2) = 0 := by
        linear_combination col
      exact dotNe ((mul_eq_zero.mp zero).resolve_left (mul_ne_zero nc nk))

end ReviewChecks
