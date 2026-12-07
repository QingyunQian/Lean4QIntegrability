module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

/-! Coordinate tests for the rank strata of the exchange matrix. -/

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor

variable {A : Matrix (Fin 3) (Fin 3) ℝ}

/-- At a nonzero pivot, vanishing minors express every column as a multiple of the
pivot column. -/
theorem eq_outer_of_pivot {i j : Fin 3} (h : A i j ≠ 0)
    (minors : ∀ k l, A i j * A k l = A i l * A k j) :
    A = Matrix.vecMulVec (fun k => A k j) (fun l => A i l / A i j) := by
  ext k l
  change A k l = A k j * (A i l / A i j)
  field_simp
  linarith only [minors k l]

theorem rank_le_one_iff_minors :
    A.rank ≤ 1 ↔ ∀ i j k l, A i k * A j l = A i l * A j k := by
  constructor
  · intro h i j k l
    let B := A.submatrix ![i, j] ![k, l]
    have le : B.rank ≤ A.rank := A.rank_submatrix_le _ _
    by_contra ne
    have d : B.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      exact sub_ne_zero.mpr ne
    have two : B.rank = 2 := Matrix.rank_of_det_ne_zero d
    omega
  · intro minors
    by_cases zero : ∀ i j, A i j = 0
    · have eq : A = 0 := Matrix.ext zero
      simp [eq]
    · push Not at zero
      obtain ⟨i, j, h⟩ := zero
      rw [eq_outer_of_pivot h (fun k l => minors i k j l)]
      exact Matrix.rank_vecMulVec_le _ _

theorem rank_three_iff_det_ne_zero : A.rank = 3 ↔ A.det ≠ 0 := by
  simpa only [Fintype.card_fin, Matrix.mulVec_surjective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using
    (Matrix.mulVec_surjective_iff_rank_eq_card (M := A)).symm

theorem rank_two_iff_minor_and_det :
    A.rank = 2 ↔ (∃ i j k l, A i k * A j l ≠ A i l * A j k) ∧ A.det = 0 := by
  have two : ¬ A.rank ≤ 1 ↔ ∃ i j k l, A i k * A j l ≠ A i l * A j k := by
    rw [rank_le_one_iff_minors]
    push Not
    rfl
  have three := rank_three_iff_det_ne_zero (A := A)
  have bound : A.rank ≤ 3 := A.rank_le_card_width
  rw [← two]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    by_contra d
    have := three.mpr d
    omega
  · rintro ⟨h, d⟩
    have ne : A.rank ≠ 3 := fun e => three.mp e d
    omega

theorem rank_pos_iff_entry : 0 < A.rank ↔ ∃ i j, A i j ≠ 0 := by
  constructor
  · contrapose!
    intro h
    have zero : A = 0 := Matrix.ext h
    simp [zero]
  · rintro ⟨i, j, h⟩
    let B : Matrix (Fin 1) (Fin 1) ℝ := A.submatrix (fun _ => i) (fun _ => j)
    have le : B.rank ≤ A.rank := A.rank_submatrix_le _ _
    have d : B.det ≠ 0 := by rwa [Matrix.det_fin_one]
    have one : B.rank = 1 := Matrix.rank_of_det_ne_zero d
    omega


theorem symmetric_iff_entries : A.IsSymm ↔ ∀ i j, A i j = A j i :=
  ⟨fun h i j => h.apply j i, fun h => Matrix.IsSymm.ext fun i j => h j i⟩

theorem fieldInImage_iff_pivot (p : Parameters) {i j : Fin 3} (h : p.J i j ≠ 0)
    (minors : ∀ k l, p.J i j * p.J k l = p.J i l * p.J k j) :
    fieldInImage p ↔ ∃ t : ℝ, ∀ k, p.b k = t * p.J k j := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨dotProduct (fun l => p.J i l / p.J i j) v, fun k => ?_⟩
    have e := congrFun hv k
    rw [eq_outer_of_pivot h minors, Matrix.vecMulVec_mulVec] at e
    simpa [mul_comm] using e.symm
  · rintro ⟨t, ht⟩
    refine ⟨Pi.single j t, funext fun k => ?_⟩
    simpa [Matrix.mulVec_single, Matrix.col, mul_comm] using (ht k).symm

theorem fieldPerpImage_iff_columns (p : Parameters) :
    fieldPerpImage p ↔ ∀ j, p.b 0 * p.J 0 j + p.b 1 * p.J 1 j + p.b 2 * p.J 2 j = 0 := by
  constructor
  · intro h j
    have e := h (Pi.single j 1)
    rw [Matrix.mulVec_single_one, dotProduct_comm] at e
    simpa [dotProduct, Matrix.col, Fin.sum_univ_three] using e
  · intro h v
    have e : p.J.vecMul p.b = 0 := funext fun j => by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using h j
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, e, zero_dotProduct]

theorem det_by_first_row :
    A.det = A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
      - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
      + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  rw [Matrix.det_fin_three]
  ring

theorem mulVec_zero_iff_rows (p : Parameters) :
    p.J.mulVec p.b = 0 ↔
      ∀ i, p.J i 0 * p.b 0 + p.J i 1 * p.b 1 + p.J i 2 * p.b 2 = 0 := by
  simp [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Lean4QIntegrability.SpinHalfNearestNeighbor
