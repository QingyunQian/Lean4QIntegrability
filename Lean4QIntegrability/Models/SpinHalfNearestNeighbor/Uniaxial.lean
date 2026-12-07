module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Mathlib.Tactic.LinearCombination

/-! The two-eigenvalue stratum in terms of its unit axis. -/

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor

open Polynomial

/-- Two principal exchange values, with the simple value `c` in the unit direction `u`. -/
noncomputable def axialMatrix (a c : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  a • 1 + (c - a) • Matrix.vecMulVec u u

theorem axialMatrix_charpoly (a c : ℝ) {u : Fin 3 → ℝ} (unit : dotProduct u u = 1) :
    (axialMatrix a c u).charpoly = (X - C a) ^ 2 * (X - C c) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly]
  simp [axialMatrix, Matrix.det_fin_three, Matrix.scalar_apply, Matrix.diagonal,
    Matrix.vecMulVec]
  simp [dotProduct, Fin.sum_univ_three] at unit
  linear_combination (a - c) * (t - a) ^ 2 * unit

theorem axialMatrix_roots (a c : ℝ) {u : Fin 3 → ℝ} (unit : dotProduct u u = 1) :
    (axialMatrix a c u).charpoly.roots = {a, a, c} := by
  rw [axialMatrix_charpoly a c unit, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _))]
  simp [two_nsmul]

theorem axialMatrix_eq_iff_entries (p : Parameters) (a c : ℝ) (u : Fin 3 → ℝ) :
    p.J = axialMatrix a c u ↔ (∀ i, p.J i i = a + (c - a) * u i * u i) ∧
      ∀ i j, i ≠ j → p.J i j = (c - a) * u i * u j := by
  constructor
  · intro h
    exact ⟨fun i => by simp [h, axialMatrix, Matrix.vecMulVec, mul_assoc],
      fun i j ne => by simp [h, axialMatrix, Matrix.vecMulVec, ne, mul_assoc]⟩
  · rintro ⟨diag, off⟩
    ext i j
    by_cases h : i = j
    · subst j; simpa [axialMatrix, Matrix.vecMulVec, mul_assoc] using diag i
    · simpa [axialMatrix, Matrix.vecMulVec, Matrix.one_apply, h, mul_assoc] using off i j h

theorem fieldOnSimpleAxis_iff_multiple (p : Parameters) {a c : ℝ} {u : Fin 3 → ℝ}
    (unit : dotProduct u u = 1) (ne : a ≠ c) (h : p.J = axialMatrix a c u) :
    fieldOnSimpleAxis p ↔ ∃ t : ℝ, ∀ i, p.b i = t * u i := by
  have simple (μ : ℝ) : p.J.charpoly.rootMultiplicity μ = 1 ↔ μ = c := by
    rw [← Polynomial.count_roots, h, axialMatrix_roots _ _ unit]
    by_cases ma : μ = a <;> by_cases mc : μ = c <;> simp_all
  have applyField (i : Fin 3) :
      p.J.mulVec p.b i = a * p.b i + (c - a) * (dotProduct u p.b * u i) := by
    simp [h, axialMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      mul_comm]
  constructor
  · rintro ⟨μ, hm, eq⟩
    have eμ := (simple μ).mp hm
    subst μ
    refine ⟨dotProduct u p.b, fun i => ?_⟩
    have e := congrFun eq i
    rw [applyField] at e
    change _ = c * p.b i at e
    apply (mul_left_cancel₀ (sub_ne_zero.mpr ne.symm) : (c - a) * _ = (c - a) * _ → _)
    linarith only [e]
  · rintro ⟨t, ht⟩
    have field : p.b = t • u := funext ht
    have dot : dotProduct u p.b = t := by rw [field, dotProduct_smul, unit]; simp
    refine ⟨c, (simple c).mpr rfl, funext fun i => ?_⟩
    change _ = c * p.b i
    rw [applyField, dot, ht i]
    ring

theorem not_multiple_iff_minor {b u : Fin 3 → ℝ} (unit : dotProduct u u = 1) :
    (¬ ∃ t : ℝ, ∀ i, b i = t * u i) ↔ ∃ i j, b i * u j ≠ b j * u i := by
  classical
  apply not_iff_comm.mp
  push Not
  constructor
  · intro minors
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra! h
      have zero : u = 0 := funext h
      simp [zero] at unit
    exact ⟨b k / u k, fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff hk]
      exact minors i k⟩
  · rintro ⟨t, h⟩ i j
    rw [h i, h j]; ring

/-- The diagonal of a symmetric three-dimensional exchange with two distinct eigenvalues
has one repeated value and one simple value. -/
private theorem repeated_and_simple (f : Fin 3 → ℝ) (count : (Finset.univ.image f).card = 2) :
    ∃ k a c, a ≠ c ∧ ∀ i, f i = if i = k then c else a := by
  have univ : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [univ] at count
  by_cases a : f 0 = f 1
  · have ne : f 0 ≠ f 2 := by rintro h; simp [← a, ← h] at count
    exact ⟨2, f 0, f 2, ne, fun i => by fin_cases i <;> simp [a]⟩
  · by_cases b : f 0 = f 2
    · exact ⟨1, f 0, f 1, a, fun i => by fin_cases i <;> simp [b]⟩
    · have eq : f 1 = f 2 := by
        by_contra ne
        simp [a, b, ne] at count
      exact ⟨0, f 1, f 0, Ne.symm a, fun i => by fin_cases i <;> simp [eq]⟩

private theorem conjugate_single (U : Matrix.unitaryGroup (Fin 3) ℝ) (k : Fin 3) :
    Unitary.conjStarAlgAut ℝ _ U (Matrix.single k k 1) =
      Matrix.vecMulVec (U.val.col k) (U.val.col k) := by
  ext i j
  fin_cases k <;> simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.single,
    Matrix.vecMulVec, Matrix.star_eq_conjTranspose, Matrix.col, Fin.sum_univ_three]

private theorem column_unit (U : Matrix.unitaryGroup (Fin 3) ℝ) (k : Fin 3) :
    dotProduct (U.val.col k) (U.val.col k) = 1 := by
  have e := congrFun (congrFun (Unitary.coe_star_mul_self U) k) k
  simpa [dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Unitary.coe_star, Matrix.col] using e

theorem uniaxial_iff (p : Parameters) :
    (symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 2) ↔
      ∃ (a c : ℝ) (u : Fin 3 → ℝ), a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧
        dotProduct u u = 1 ∧ p.J = axialMatrix a c u := by
  constructor
  · rintro ⟨symm, rank, count⟩
    have h := Matrix.isHermitian_iff_isSymm.mpr symm
    have count' : (Finset.univ.image h.eigenvalues).card = 2 := by
      rwa [← roots_eq_image p h]
    obtain ⟨k, a, c, ne, vals⟩ := repeated_and_simple h.eigenvalues count'
    have nz (i) : h.eigenvalues i ≠ 0 := by
      intro zero
      apply (rank_three_iff_zero_not_root p).mp rank
      rw [roots_eq_image p h, ← zero]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have ca : c ≠ 0 := by simpa [vals] using nz k
    obtain ⟨l, hl⟩ := exists_ne k
    have aa : a ≠ 0 := by simpa [vals, hl] using nz l
    have diag : Matrix.diagonal h.eigenvalues =
        a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (c - a) • Matrix.single k k 1 := by
      ext i j
      by_cases ij : i = j
      · subst j
        by_cases ik : i = k
        · subst i; simp [vals, Matrix.single]
        · simp [vals, Matrix.single, ik, Ne.symm ik]
      · have off : ¬ (k = i ∧ k = j) := fun h => ij (h.1.symm.trans h.2)
        simp [Matrix.diagonal, Matrix.single, off, ij]
    refine ⟨a, c, _, aa, ca, ne, column_unit h.eigenvectorUnitary k, ?_⟩
    refine (diagonalize_real p h).trans ?_
    rw [diag, map_add, map_smul, map_smul, map_one, conjugate_single]
    rfl
  · rintro ⟨a, c, u, na, nc, ne, unit, h⟩
    have roots := axialMatrix_roots a c unit
    refine ⟨?_, ?_, ?_⟩
    · change p.J.IsSymm
      rw [h, symmetric_iff_entries]
      intro i j
      by_cases eq : i = j <;> simp [axialMatrix, Matrix.vecMulVec, eq, Ne.symm, mul_comm]
    · rw [rank_three_iff_zero_not_root p, h, roots]
      simp [Ne.symm na, Ne.symm nc]
    · unfold distinctEigenvalues
      rw [h, roots]
      simp [ne]

end Lean4QIntegrability.SpinHalfNearestNeighbor
