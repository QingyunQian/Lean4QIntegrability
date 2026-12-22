module

public import Lean4QIntegrability.Core.Physical.Family
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open Filter Topology

namespace Lean4QIntegrability
noncomputable section

namespace Physical

variable {ι : Type*} [Fintype ι]

/-- The normalization counts physical states only. -/
def normalizedTrace (A : Matrix ι ι ℂ) : ℂ :=
  A.trace / Fintype.card ι

/-- Squared normalized Hilbert–Schmidt norm. -/
def hsSquared (A : Matrix ι ι ℂ) : ℝ :=
  (normalizedTrace (A.conjTranspose * A)).re

theorem hsSquared_eq (A : Matrix ι ι ℂ) :
    hsSquared A = (∑ i, ∑ j, Complex.normSq (A j i)) / Fintype.card ι := by
  simp only [hsSquared, normalizedTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.div_natCast_re, Complex.re_sum, Complex.ofReal_re]

theorem hsSquared_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hsSquared A := by
  rw [hsSquared_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _) (Nat.cast_nonneg _)

theorem normalizedTrace_conjTranspose (A : Matrix ι ι ℂ) :
    normalizedTrace A.conjTranspose = star (normalizedTrace A) := by
  simp [normalizedTrace, Matrix.trace_conjTranspose]

variable [DecidableEq ι]

def centered (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A - normalizedTrace A • (1 : Matrix ι ι ℂ)

theorem centered_scalar [Nonempty ι] (z : ℂ) :
    centered (z • (1 : Matrix ι ι ℂ)) = 0 := by
  simp [centered, normalizedTrace, Matrix.trace_smul, Fintype.card_ne_zero]

theorem centered_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (centered A).IsHermitian := by
  rw [Matrix.IsHermitian, centered, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    ← normalizedTrace_conjTranspose, hA.eq, Matrix.conjTranspose_one]

end Physical

namespace PhysicalChainFamily

variable {b : Boundary} (H : PhysicalChainFamily b)

/-- Operators on all allowed physical spaces, in their given bases. -/
abbrev OperatorFamily := ∀ L hL, H.Phys L hL

/-- Take limits along all allowed lengths, including sparse sets of lengths. -/
def lengthFilter : Filter H.sizes :=
  comap (fun L : H.sizes => L.val) atTop

theorem lengthFilter_neBot (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) :
    H.lengthFilter.NeBot := by
  apply comap_neBot
  intro s hs
  obtain ⟨M, hM⟩ := mem_atTop_sets.mp hs
  obtain ⟨L, hL, large⟩ := unbounded M
  exact ⟨⟨L, hL⟩, hM L large⟩

theorem eventually_length_iff (P : H.sizes → Prop) :
    (∀ᶠ L in H.lengthFilter, P L) ↔ ∃ B : ℕ, ∀ L hL, B ≤ L → P ⟨L, hL⟩ := by
  constructor
  · rintro ⟨s, hs, sub⟩
    obtain ⟨B, hB⟩ := mem_atTop_sets.mp hs
    exact ⟨B, fun L hL large => sub (a := ⟨L, hL⟩) (hB L large)⟩
  · rintro ⟨B, hB⟩
    exact ⟨Set.Ici B, Ici_mem_atTop B, fun L large => hB L.val L.property large⟩

/-- Variance of a self-adjoint family divided by the ring length. -/
def variancePerSite (A : H.OperatorFamily) (L : H.sizes) : ℝ :=
  (Physical.normalizedTrace (Physical.centered (A L.val L.property) ^ 2)).re / L.val

theorem variancePerSite_eq_hsSquared (A : H.OperatorFamily) (L : H.sizes)
    (hA : (A L.val L.property).IsHermitian) :
    H.variancePerSite A L =
      Physical.hsSquared (Physical.centered (A L.val L.property)) / L.val := by
  rw [variancePerSite, Physical.hsSquared, (Physical.centered_hermitian hA).eq, pow_two]

/-- A finite strictly positive limit for the variance per site, along all allowed lengths. -/
def PositiveVariance (A : H.OperatorFamily) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (H.variancePerSite A) H.lengthFilter (𝓝 c)

theorem not_positiveVariance_of_limit_zero (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    {A : H.OperatorFamily} (zero : Tendsto (H.variancePerSite A) H.lengthFilter (𝓝 0)) :
    ¬ H.PositiveVariance A := by
  let : H.lengthFilter.NeBot := H.lengthFilter_neBot unbounded
  rintro ⟨c, hc, lim⟩
  exact hc.ne (tendsto_nhds_unique zero lim)

/-- A scalar family may vary arbitrarily with length, but its centered variance vanishes. -/
theorem not_positiveVariance_of_scalar (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    (nonempty : ∀ L hL, Nonempty (H.Basis L hL)) {A : H.OperatorFamily}
    (scalar : ∀ L hL, ∃ z : ℂ, A L hL = z • (1 : H.Phys L hL)) :
    ¬ H.PositiveVariance A := by
  apply H.not_positiveVariance_of_limit_zero unbounded
  have zero : H.variancePerSite A = fun _ => 0 := by
    funext L
    let : Nonempty (H.Basis L.val L.property) := nonempty _ _
    obtain ⟨z, hz⟩ := scalar L.val L.property
    simp [variancePerSite, hz, Physical.centered_scalar, Physical.normalizedTrace]
  rw [zero]
  exact tendsto_const_nhds

end PhysicalChainFamily
end
end Lean4QIntegrability
