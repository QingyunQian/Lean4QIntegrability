module

public import Lean4QIntegrability.Core.Quasilocal.UniformVariance
public import Mathlib.Topology.Instances.Matrix

/-! # Independence and the limiting covariance matrix

The matrix uses the real part of the normalized physical trace of
the product of centered operators, divided by the chain length.
Independence is equivalent to a positive definite matrix limit.
It also forces positive definiteness on every sufficiently long
allowed chain. -/

@[expose] public section

namespace Lean4QIntegrability.PhysicalChainFamily
noncomputable section

open Filter Topology Matrix Physical

variable {b : Boundary} {m : ℕ} (H : PhysicalChainFamily b)

/-- The real per-site covariance matrix for a finite group of operators. -/
def covarianceMatrix (Q : Fin m → H.OperatorFamily) (L : H.sizes) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => H.covariancePerSite (Q i) (Q j) L

@[simp] theorem covarianceMatrix_apply (Q : Fin m → H.OperatorFamily) (L : H.sizes)
    (i j : Fin m) :
    H.covarianceMatrix Q L i j = H.covariancePerSite (Q i) (Q j) L := rfl

theorem covariancePerSite_comm (A B : H.OperatorFamily) (L : H.sizes) :
    H.covariancePerSite A B L = H.covariancePerSite B A L := by
  rw [covariancePerSite, covariancePerSite, normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

theorem covarianceMatrix_isHermitian (Q : Fin m → H.OperatorFamily) (L : H.sizes) :
    (H.covarianceMatrix Q L).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, covarianceMatrix_apply,
    covarianceMatrix_apply, covariancePerSite_comm]

theorem covarianceMatrix_tendsto_iff (Q : Fin m → H.OperatorFamily)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Tendsto (H.covarianceMatrix Q) H.lengthFilter (𝓝 M) ↔
      ∀ i j, Tendsto (H.covariancePerSite (Q i) (Q j)) H.lengthFilter (𝓝 (M i j)) := by
  constructor
  · intro t i j
    exact ((continuous_id.matrix_elem i j).tendsto M).comp t
  intro h
  have entries : Tendsto (fun L i j => H.covariancePerSite (Q i) (Q j) L)
      H.lengthFilter (𝓝 (fun i j => M i j : Fin m → Fin m → ℝ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  exact entries

theorem variancePerSite_eq_dotProduct (Q : Fin m → H.OperatorFamily)
    (v : Fin m → ℝ) (L : H.sizes) :
    H.variancePerSite (fun N hN => ∑ a, (v a : ℂ) • Q a N hN) L =
      v ⬝ᵥ (H.covarianceMatrix Q L *ᵥ v) := by
  rw [variancePerSite_combination]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, covarianceMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Convergence of the matrices gives the variance limit of every fixed direction. -/
theorem variancePerSite_tendsto_of_covariance {Q : Fin m → H.OperatorFamily}
    {M : Matrix (Fin m) (Fin m) ℝ} (t : Tendsto (H.covarianceMatrix Q) H.lengthFilter (𝓝 M))
    (v : Fin m → ℝ) :
    Tendsto (H.variancePerSite (fun N hN => ∑ a, (v a : ℂ) • Q a N hN))
      H.lengthFilter (𝓝 (v ⬝ᵥ (M *ᵥ v))) := by
  have eval : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => v ⬝ᵥ (A *ᵥ v)) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact ((eval.tendsto M).comp t).congr fun L => (H.variancePerSite_eq_dotProduct Q v L).symm

/-- Positivity in every fixed direction is equivalent to convergence to
one positive definite matrix. The zero-dimensional case is included. -/
theorem positiveVariance_iff_covariance_limit (Q : Fin m → H.OperatorFamily)
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) :
    (∀ v : Fin m → ℝ, v ≠ 0 →
      H.PositiveVariance (fun N hN => ∑ a, (v a : ℂ) • Q a N hN)) ↔
    ∃ M : Matrix (Fin m) (Fin m) ℝ, M.PosDef ∧
      Tendsto (H.covarianceMatrix Q) H.lengthFilter (𝓝 M) := by
  constructor
  · intro pos
    let : H.lengthFilter.NeBot := H.lengthFilter_neBot unbounded
    choose A entry using H.exists_covariancePerSite_limit Q pos
    let M := Matrix.of A
    have t : Tendsto (H.covarianceMatrix Q) H.lengthFilter (𝓝 M) :=
      (H.covarianceMatrix_tendsto_iff Q M).mpr entry
    refine ⟨M, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_, t⟩
    · exact Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto t
        (Eventually.of_forall (H.covarianceMatrix_isHermitian Q))
    intro v hv
    obtain ⟨c, hc, limit⟩ := pos v hv
    rw [star_trivial, tendsto_nhds_unique (H.variancePerSite_tendsto_of_covariance t v) limit]
    exact hc
  rintro ⟨M, pos, t⟩ v hv
  exact ⟨_, by simpa only [star_trivial] using pos.dotProduct_mulVec_pos hv,
    H.variancePerSite_tendsto_of_covariance t v⟩

theorem eventually_posDef_of_positiveVariance (Q : Fin m → H.OperatorFamily)
    (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    (positive : ∀ v : Fin m → ℝ, v ≠ 0 →
      H.PositiveVariance (fun N hN => ∑ a, (v a : ℂ) • Q a N hN)) :
    ∀ᶠ L in H.lengthFilter, (H.covarianceMatrix Q L).PosDef := by
  obtain ⟨c, hc, _, _, B, bounds⟩ := H.uniformVariance_of_positive Q unbounded positive
  refine (H.eventually_length_iff _).mpr ⟨B, ?_⟩
  intro L hL large
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (H.covarianceMatrix_isHermitian Q _) ?_
  intro v hv
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  have pos : 0 < ∑ a, v a ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩
  rw [star_trivial, ← H.variancePerSite_eq_dotProduct]
  exact (mul_pos hc pos).trans_le (bounds L hL large v).1

variable {F : PhysicalChainFamily .periodic} {Q : Fin m → F.OperatorFamily}

theorem independent_iff_covariance_limit (unbounded : ∀ M : ℕ, ∃ L ∈ F.sizes, M ≤ L) :
    F.Independent Q ↔ ∃ M : Matrix (Fin m) (Fin m) ℝ, M.PosDef ∧
      Tendsto (F.covarianceMatrix Q) F.lengthFilter (𝓝 M) :=
  F.positiveVariance_iff_covariance_limit Q unbounded

/-- The quantifier over the entire real direction space is inside the
eventual statement, so the direction may depend on the length. -/
theorem Independent.eventually_posDef (h : F.Independent Q)
    (unbounded : ∀ M : ℕ, ∃ L ∈ F.sizes, M ≤ L) :
    ∀ᶠ L in F.lengthFilter, (F.covarianceMatrix Q L).PosDef :=
  F.eventually_posDef_of_positiveVariance Q unbounded h

end
end Lean4QIntegrability.PhysicalChainFamily
