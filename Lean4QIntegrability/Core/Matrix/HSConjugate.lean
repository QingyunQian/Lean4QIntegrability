module

public import Lean4QIntegrability.Core.Matrix.HSAdjoint

/-! # Transporting commutators by conjugation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath

open Matrix

variable {ι : Type*} [DecidableEq ι]

theorem hsLie_sum [Finite ι] {α : Type*} (s : Finset α) (A : α → Matrix ι ι ℂ) :
    hsLie (∑ i ∈ s, A i) = ∑ i ∈ s, hsLie (A i) := by
  let := Fintype.ofFinite ι
  apply Matrix.ext_of_mulVec_single
  intro k
  obtain ⟨X, eq⟩ := (Matrix.vec_bijective (m := ι) (n := ι) (R := ℂ)).surjective
    (Pi.single k 1)
  rw [← eq, hsLie_mulVec, Matrix.sum_mulVec]
  simp only [hsLie_mulVec, Ring.lie_def, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib, Matrix.vec_sum]

variable [Fintype ι]

/-- Conjugation intertwines the commutator actions before and after
the change of basis, without requiring a unitary change of basis. -/
theorem hsLie_conjugate_mul_hsAd {D : Matrix ι ι ℂ} (unit : IsUnit D) (A : Matrix ι ι ℂ) :
    hsLie (D * A * D⁻¹) * hsAd D = hsAd D * hsLie A := by
  have pair (X Y : Matrix ι ι ℂ) :
      D * X * D⁻¹ * (D * Y * D⁻¹) = D * (X * Y) * D⁻¹ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ D⁻¹ D, Matrix.nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp unit),
      Matrix.mul_one]
  apply Matrix.ext_of_mulVec_single
  intro k
  obtain ⟨X, eq⟩ := (Matrix.vec_bijective (m := ι) (n := ι) (R := ℂ)).surjective
    (Pi.single k 1)
  rw [← eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsAd_mulVec,
    hsLie_mulVec, hsLie_mulVec, hsAd_mulVec, Ring.lie_def, Ring.lie_def, pair, pair,
    Matrix.mul_sub, Matrix.sub_mul]

theorem hsLie_conjugate {D : Matrix ι ι ℂ} (unit : IsUnit D) (A : Matrix ι ι ℂ) :
    hsLie (D * A * D⁻¹) = hsAd D * hsLie A * hsAd D⁻¹ := by
  rw [← hsLie_conjugate_mul_hsAd unit, Matrix.mul_assoc _ (hsAd D) (hsAd D⁻¹),
    ← hsAd_mul,
    Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp unit), hsAd_one, Matrix.mul_one]

end Lean4QIntegrability.MatrixPath
