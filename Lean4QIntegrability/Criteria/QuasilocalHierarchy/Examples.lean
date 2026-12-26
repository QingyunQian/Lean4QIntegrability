module

public import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic

@[expose] public section

namespace Lean4QIntegrability.QuasilocalHierarchy

open Physical

variable {b : Boundary} (H : PhysicalChainFamily b) (L : ℕ) (hL : L ∈ H.sizes)

-- The scalar itself works even at range zero, with both sides of the bound zero.
example [Nonempty (H.Basis L hL)] (z : ℂ) (K ρ : ℝ) :
    Approximable H L hL K ρ (z • (1 : H.Phys L hL)) := by
  intro k
  refine ⟨_, (H.localSpace L hL k).smul_mem z (H.one_mem_localSpace L hL k), ?_⟩
  simp [centered_scalar, hsSquared, normalizedTrace]

/-- A common exact range r permits any decay ratio. Below r use the trace scalar. -/
theorem approximable_of_local {r : ℕ} {A : H.Phys L hL}
    (localA : A ∈ H.localSpace L hL r) {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1) :
    Approximable H L hL (ρ ^ r)⁻¹ ρ A := by
  intro k
  rcases le_total r k with hr | hk
  · refine ⟨A, H.localSpace_mono L hL hr localA, ?_⟩
    have zero : hsSquared (A - A) = 0 := by simp [hsSquared, normalizedTrace]
    rw [zero]
    exact mul_nonneg (mul_nonneg (inv_pos.mpr (pow_pos pos r)).le (pow_pos pos k).le)
      (hsSquared_nonneg _)
  · refine ⟨_, (H.localSpace L hL k).smul_mem (normalizedTrace A)
      (H.one_mem_localSpace L hL k), ?_⟩
    exact le_mul_of_one_le_left (hsSquared_nonneg (centered A))
      ((one_le_inv_mul₀ (pow_pos pos r)).mpr (pow_le_pow_of_le_one pos.le lt.le hk))

-- The common range and threshold may both depend on the requested number of directions.
example (spaces : ∀ n : ℕ, 1 ≤ n → ∃ r B : ℕ, ∀ L (hL : L ∈ H.sizes), B ≤ L →
    ∃ V : Submodule ℝ (H.Phys L hL),
      (∀ A ∈ V, A.IsHermitian) ∧
      1 ∈ V ∧ H.hamiltonian L hL ∈ V ∧
      n + Module.finrank ℝ (Submodule.span ℝ {1, H.hamiltonian L hL}) ≤ Module.finrank ℝ V ∧
      (∀ A ∈ V, ∀ F ∈ V, Commute A F) ∧
      ∀ A ∈ V, A ∈ H.localSpace L hL r) :
    (criterion b).property H := by
  intro n hn
  obtain ⟨r, B, h⟩ := spaces n hn
  obtain ⟨ρ, pos, lt⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨(ρ ^ r)⁻¹, ρ, inv_pos.mpr (pow_pos pos r), pos, lt, B, ?_⟩
  intro L hL large
  obtain ⟨V, herm, one, energy, dim, comm, bound⟩ := h L hL large
  exact ⟨V, herm, one, energy, dim, comm, fun A hA =>
    approximable_of_local H L hL (bound A hA) pos lt⟩

-- In a candidate containing H + cP the bound also applies to the isolated direction P.
example {n : ℕ} {K ρ c : ℝ} {V : Submodule ℝ (H.Phys L hL)} (P : H.Phys L hL)
    (w : Witness H L hL n K ρ V) (hc : c ≠ 0) (mixed : H.hamiltonian L hL + c • P ∈ V) :
    Approximable H L hL K ρ P := by
  obtain ⟨_, _, energy, _, _, bound⟩ := w
  apply bound
  simpa only [add_sub_cancel_left, inv_smul_smul₀ hc] using V.smul_mem c⁻¹ (V.sub_mem mixed energy)

-- A unit-norm centered energy at distance one from range L - 1 defeats every uniform bound.
example (tail : ∀ M : ℕ, ∃ L, ∃ hL : L ∈ H.sizes, M ≤ L ∧
    hsSquared (centered (H.hamiltonian L hL)) = 1 ∧
    ∀ D ∈ H.localSpace L hL (L - 1), 1 ≤ hsSquared (H.hamiltonian L hL - D)) :
    ¬ (criterion b).property H := by
  intro h
  obtain ⟨K, ρ, hK, _, hρ, B, spaces⟩ := h 1 le_rfl
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hK) hρ
  obtain ⟨L, hL, large, unit, far⟩ := tail (max B (k + 1))
  obtain ⟨_, _, _, energy, _, _, bound⟩ := spaces L hL (le_of_max_le_left large)
  obtain ⟨D, localD, err⟩ := bound _ energy k
  rw [unit, mul_one] at err
  have lower := far D (H.localSpace_mono L hL (show k ≤ L - 1 by omega) localD)
  exact (not_lt_of_ge (lower.trans err))
    ((mul_lt_mul_of_pos_left hk hK).trans_eq (mul_inv_cancel₀ hK.ne'))

-- Even one empty physical basis violates the scope, regardless of thresholds.
example (empty : IsEmpty (H.Basis L hL)) : ¬ (criterion b).applicable H := by
  intro h
  exact not_nonempty_iff.mpr empty (h.2.2.2 L hL)

-- On a one-dimensional physical space every self-adjoint operator is a real scalar.
example (small : ∀ B : ℕ, ∃ L, ∃ hL : L ∈ H.sizes, B ≤ L ∧
    Nonempty (H.Basis L hL) ∧ Subsingleton (H.Basis L hL)) :
    ¬ (criterion b).property H := by
  intro h
  obtain ⟨_, _, _, _, _, B, spaces⟩ := h 1 le_rfl
  obtain ⟨L, hL, large, ⟨i⟩, unique⟩ := small B
  obtain ⟨V, herm, one, energy, dim, _⟩ := spaces L hL large
  have eq : V = Submodule.span ℝ {1, H.hamiltonian L hL} := by
    apply le_antisymm
    · intro A hA
      have scalar : A = (A i i).re • (1 : H.Phys L hL) := by
        apply Matrix.ext
        intro j k
        rw [unique.elim j i, unique.elim k i, Matrix.smul_apply, Matrix.one_apply_eq,
          Complex.real_smul, mul_one, eq_comm, ← Complex.conj_eq_iff_re,
          ← Complex.star_def, ← Matrix.conjTranspose_apply, (herm A hA).eq]
      rw [scalar]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · apply Submodule.span_le.mpr
      rintro A (rfl | rfl)
      · exact one
      · exact energy
  rw [eq, Nat.one_add] at dim
  exact Nat.not_succ_le_self _ dim

end Lean4QIntegrability.QuasilocalHierarchy
