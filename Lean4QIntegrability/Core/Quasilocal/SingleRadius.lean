module

public import Lean4QIntegrability.Core.Quasilocal.Translation

/-! # Quasilocality from a single fixed radius -/

@[expose] public section

namespace Lean4QIntegrability.PhysicalChainFamily
noncomputable section

open Physical Filter Topology

/-- One bounded family of local representatives at a fixed radius
suffices if its average agrees eventually with the centered operator
per site. The density need only converge along the allowed lengths.
For `L ≥ 2*r+2` this radius is strictly below the terminal one, so
all other representatives can be zero and there is no remainder. -/
theorem ql_of_single_radius (H : PhysicalChainFamily .periodic)
    (X : H.OperatorFamily) (r : ℕ)
    (D : ∀ L, L ∈ H.sizes → Op (Fin H.dim) (Fin (2 * r + 1)))
    (limit : Op (Fin H.dim) (Fin (2 * r + 1)))
    (converges : ∀ i j, Tendsto (fun L : H.sizes => D L.val L.property i j)
      H.lengthFilter (𝓝 (limit i j))) (B : ℕ)
    (inv : ∀ L hL, B ≤ L → H.ShiftInvariant L hL)
    (avg : ∀ L hL, B ≤ L → ∀ hr : r < L / 2, H.centeredPerSite X L hL =
      H.translationAverage L hL (H.embedDensity L hL r hr (D L hL)))
    {C : ℝ} (pos : 0 < C)
    (bound : ∀ L hL, B ≤ L → ∀ hr : r < L / 2, hsSquared (H.embedDensity L hL r hr (D L hL)) ≤ C) :
    H.QL X := by
  let d : H.DensityFamily := fun s L hL =>
    Function.update (fun j => (0 : Op (Fin H.dim) (Fin (2 * j + 1)))) r (D L hL) s
  have own (L hL) : d r L hL = D L hL := Function.update_self _ _ _
  have other {s : ℕ} (ne : s ≠ r) (L hL) : d s L hL = 0 := Function.update_of_ne ne _ _
  have zero (L hL) (s : ℕ) (hs : s < L / 2) (ne : s ≠ r) :
      H.embedDensity L hL s hs (d s L hL) = 0 := by
    simp [other ne, embedDensity]
  let ρ : ℝ := 1 / 2
  have pρ : 0 < ρ := by unfold ρ; norm_num
  refine ⟨max B (2 * r + 2), C / ρ ^ r, ρ, d, by positivity, pρ,
    by unfold ρ; norm_num, ?_, ?_, ?_, ?_⟩
  · intro s
    by_cases ne : s = r
    · subst s
      exact ⟨limit, fun i j => by simp only [own]; exact converges i j⟩
    exact ⟨0, fun i j => by simp only [other ne]; exact tendsto_const_nhds⟩
  · intro L hL large
    have big : B ≤ L := by omega
    rw [avg L hL big (by omega), H.translationAverage_idempotent L hL (inv L hL big)]
  · intro L hL large s hs
    by_cases eq : s = r
    · subst s
      rw [own, div_mul_cancel₀ _ (pow_pos pρ _).ne']
      exact bound L hL (by omega) hs
    rw [zero L hL s hs eq]
    simp only [hsSquared, normalizedTrace, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.trace_zero, zero_div, Complex.zero_re]
    positivity
  intro L hL large
  let j : Fin (L / 2) := ⟨r, by omega⟩
  have sum : H.densitySum d L hL = H.embedDensity L hL r j.isLt (D L hL) := by
    rw [densitySum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · exact congrArg (H.embedDensity L hL r j.isLt) (own L hL)
    intro s _ ne
    exact zero L hL s.val s.isLt (fun e => ne (Fin.ext e))
  rw [sum, avg L hL (by omega) j.isLt, sub_self]
  simp only [hsSquared, normalizedTrace, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.trace_zero, zero_div, Complex.zero_re]
  positivity

end
end Lean4QIntegrability.PhysicalChainFamily
