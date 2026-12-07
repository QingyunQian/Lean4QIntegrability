module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Data.Finset.Sort

/-! Spectral tests for the full-rank exchange strata in the catalog. -/

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor

variable (p : Parameters)

/-- Coordinate form of a real eigenpair, including the requirement of a nonzero vector. -/
def eigenpair (t : ℝ) (v : Fin 3 → ℝ) : Prop :=
  (∃ i, v i ≠ 0) ∧ ∀ i, p.J i 0 * v 0 + p.J i 1 * v 1 + p.J i 2 * v 2 = t * v i

theorem mem_roots_iff_eigenpair (t : ℝ) :
    t ∈ p.J.charpoly.roots.toFinset ↔ ∃ v, eigenpair p t v := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots p.J.charpoly_monic.ne_zero,
    ← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv, ne⟩ := h.exists_hasEigenvector
    refine ⟨v, by simpa [funext_iff] using ne, ?_⟩
    have e := Module.End.mem_eigenspace_iff.mp hv
    simpa [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using e
  · rintro ⟨v, ne, e⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr (funext fun i => ?_), by simpa [funext_iff] using ne⟩
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using e i

theorem rank_three_iff_zero_not_root : p.J.rank = 3 ↔ 0 ∉ p.J.charpoly.roots.toFinset := by
  rw [rank_three_iff_det_ne_zero]
  apply not_congr
  rw [← Matrix.exists_mulVec_eq_zero_iff, mem_roots_iff_eigenpair]
  simp [eigenpair, funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Three distinct nonzero real eigenvalues exhaust the roots of a cubic. -/
theorem full_rank_of_three_eigenpairs {a : Fin 3 → ℝ} (inj : Function.Injective a)
    (nonzero : ∀ i, a i ≠ 0) (eigen : ∀ i, ∃ v, eigenpair p (a i) v) :
    p.J.rank = 3 ∧ distinctEigenvalues p = 3 := by
  let s := p.J.charpoly.roots.toFinset
  have bound : s.card ≤ 3 := by
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq p.J.charpoly_natDegree_eq_dim)
  have incl : Finset.univ.image a ⊆ s := by
    simpa only [Finset.image_subset_iff, Finset.mem_univ, forall_const] using fun i => (mem_roots_iff_eigenpair p _).mpr (eigen i)
  have card : (Finset.univ.image a).card = 3 := by rw [Finset.card_image_of_injective _ inj]; rfl
  have eq := Finset.eq_of_subset_of_card_le incl (by omega)
  refine ⟨(rank_three_iff_zero_not_root p).mpr ?_, ?_⟩
  · change 0 ∉ s
    rw [← eq]
    simpa using nonzero
  · change s.card = 3
    rwa [← eq]

theorem ordered_eigenpairs_of_full (rank : p.J.rank = 3) (count : distinctEigenvalues p = 3) :
    ∃ a : Fin 3 ↪o ℝ, (∀ i, a i ≠ 0) ∧ ∀ i, ∃ v, eigenpair p (a i) v := by
  let s := p.J.charpoly.roots.toFinset
  let a := s.orderEmbOfFin count
  have mem (i) : a i ∈ s := s.orderEmbOfFin_mem count i
  exact ⟨a, fun i e => (rank_three_iff_zero_not_root p).mp rank (e ▸ mem i),
    fun i => (mem_roots_iff_eigenpair p _).mp (mem i)⟩


theorem roots_eq_image (h : p.J.IsHermitian) :
    p.J.charpoly.roots.toFinset = Finset.univ.image h.eigenvalues := by
  ext t
  simp [h.roots_charpoly_eq_eigenvalues, Fin.exists_fin_succ, eq_comm]

theorem diagonalize_real (h : p.J.IsHermitian) :
    p.J = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (Matrix.diagonal h.eigenvalues) :=
  h.spectral_theorem

theorem scalar_of_single_eigenvalue (h : p.J.IsHermitian) (count : distinctEigenvalues p = 1) :
    ∃ a : ℝ, p.J = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp count
  have ea (i : Fin 3) : h.eigenvalues i = a := by
    have mem : h.eigenvalues i ∈ p.J.charpoly.roots.toFinset := by rw [roots_eq_image p h]; simp
    simpa [ha] using mem
  have diag : Matrix.diagonal h.eigenvalues = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    by_cases ij : i = j <;> simp [Matrix.diagonal, ea, ij]
  exact ⟨a, by rw [diagonalize_real p h, diag, map_smul, map_one]⟩

theorem full_rank_scalar_iff :
    xxx p ↔ ∃ a : ℝ, a ≠ 0 ∧ p.J = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · rintro ⟨hs, rank, d⟩
    obtain ⟨a, h⟩ := scalar_of_single_eigenvalue p (Matrix.isHermitian_iff_isSymm.mpr hs) d
    refine ⟨a, ?_, h⟩
    rintro rfl
    simp [h] at rank
  · rintro ⟨a, nz, h⟩
    have diag : p.J = Matrix.diagonal (fun _ => a) := by
      rw [h]; ext i j; by_cases eq : i = j <;> simp [Matrix.diagonal, eq]
    refine ⟨?_, ?_, ?_⟩
    · change p.J.IsSymm
      rw [diag]; exact Matrix.isSymm_diagonal _
    · rw [rank_three_iff_det_ne_zero, diag, Matrix.det_diagonal]
      simp [nz]
    · unfold distinctEigenvalues
      rw [diag, Matrix.charpoly_diagonal]
      simp

end Lean4QIntegrability.SpinHalfNearestNeighbor
