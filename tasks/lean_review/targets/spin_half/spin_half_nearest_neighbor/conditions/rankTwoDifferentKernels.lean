import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∃ i j k l : Fin 3, p.J i k * p.J j l ≠ p.J i l * p.J j k) ∧ (∃ x : Fin 3 → ℝ, (∀ i : Fin 3, p.J i 0 * x 0 + p.J i 1 * x 1 + p.J i 2 * x 2 = 0) ∧ (∃ j : Fin 3, p.J 0 j * x 0 + p.J 1 j * x 1 + p.J 2 j * x 2 ≠ 0))

/-- The two null spaces have equal dimension. If they differ, the right kernel
contains a vector outside the left kernel. -/
private theorem different_kernels (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (¬ ∀ v, A.mulVec v = 0 ↔ A.transpose.mulVec v = 0) ↔
      ∃ v, A.mulVec v = 0 ∧ A.transpose.mulVec v ≠ 0 := by
  classical
  constructor
  · intro differ
    by_contra! included
    let K := LinearMap.ker A.mulVecLin
    let L := LinearMap.ker A.transpose.mulVecLin
    have right : A.rank + Module.finrank ℝ K = 3 := by
      simpa [K, Matrix.rank] using A.mulVecLin.finrank_range_add_finrank_ker
    have left : A.transpose.rank + Module.finrank ℝ L = 3 := by
      simpa [L, Matrix.rank] using A.transpose.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.rank_transpose] at left
    have same : K = L := Submodule.eq_of_le_of_finrank_eq (fun v hv => included v hv) (by omega)
    apply differ
    intro v
    change v ∈ K ↔ v ∈ L
    rw [same]
  · rintro ⟨v, hz, hn⟩ same
    exact hn ((same v).mp hz)

theorem equivalent (p : Parameters) :
    rankTwoDifferentKernels p ↔ reference p := by
  unfold rankTwoDifferentKernels reference
  rw [rank_two_iff_minor_and_det, different_kernels]
  have rows (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
      A.mulVec x = 0 ↔ ∀ i, A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2 = 0 := by
    simp [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have witness (x : Fin 3 → ℝ) := not_congr (rows p.J.transpose x)
  push Not at witness
  constructor
  · rintro ⟨⟨minor, _⟩, x, hx, ht⟩
    exact ⟨minor, x, (rows p.J x).mp hx, (witness x).mp ht⟩
  · rintro ⟨minor, x, hx, ht⟩
    have right := (rows p.J x).mpr hx
    have left := (witness x).mpr ht
    refine ⟨⟨minor, ?_⟩, x, right, left⟩
    by_contra hdet
    have zero := p.J.eq_zero_of_mulVec_eq_zero hdet right
    exact left (by simp [zero])

end ReviewChecks
