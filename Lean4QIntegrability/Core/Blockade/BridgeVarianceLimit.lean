module

public import Lean4QIntegrability.Core.Blockade.BridgeCovarianceSum

/-! # Thermodynamic variance of a fixed local translation sum -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Chain Filter Matrix Physical Topology
open Finset

variable {L m : ℕ} (h : m + 2 ≤ L) (i : Fin L) (D E : BridgeOperator m)

private theorem around_ring [NeZero L] (f : Fin L → ℂ) :
    ∑ j, f j = ∑ j ∈ range L, f (offset i j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have step (j : Fin L) : offset i j = i + j := by
    apply Fin.ext
    simp [Fin.add_def]
  simp only [step]
  exact (Equiv.sum_comp (Equiv.addLeft i) f).symm

private theorem trace_of_sum {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    (f : κ → Matrix ι ι ℂ) :
    normalizedTrace (∑ j, f j) = ∑ j, normalizedTrace (f j) := by
  simp only [normalizedTrace, Matrix.trace_sum, sum_div]

private theorem trace_of_centered {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) :
    normalizedTrace (centered A * centered B) =
      normalizedTrace (A * B) - normalizedTrace A * normalizedTrace B := by
  have center : (centered A).trace = 0 := by
    simp [centered, normalizedTrace, trace_smul, Fintype.card_ne_zero]
  rw [show centered B = B - normalizedTrace B • 1 from rfl, mul_sub, mul_smul_comm,
    Matrix.mul_one, normalizedTrace, Matrix.trace_sub, Matrix.trace_smul, center, smul_zero, sub_zero,
    centered, sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    sub_div, smul_eq_mul, mul_div_assoc]
  rfl

/-- The variance of a translation sum is the sum of connected pairings
times the circumference. The first window can start at any site. -/
theorem centered_sum_bridgeRegion_mul :
    normalizedTrace (centered (∑ j, bridgeRegion h j D) * centered (∑ j, bridgeRegion h j E)) =
      (L : ℂ) * ∑ d ∈ range L, bridgeCovariance h i d D E := by
  let : NeZero L := ⟨by omega⟩
  let : Nonempty (Basis .periodic L) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
  have row (j : Fin L) :
      (∑ k : Fin L, (normalizedTrace (bridgeRegion h j D * bridgeRegion h k E) -
        normalizedTrace (bridgeRegion h j D) * normalizedTrace (bridgeRegion h k E))) =
          ∑ d ∈ range L, bridgeCovariance h i d D E := by
    rw [around_ring j]
    exact sum_congr rfl fun d _ => bridgeCovariance_start h i D E j d
  rw [trace_of_centered]
  simp only [sum_mul, trace_of_sum]
  simp only [mul_sum, trace_of_sum, ← sum_sub_distrib]
  rw [sum_congr rfl (fun j _ => row j), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sum]

theorem hsSquared_centered_sum_bridgeRegion :
    hsSquared (centered (∑ j, bridgeRegion h j D)) / L =
      (∑ d ∈ range L, bridgeCovariance h i d (star D) D).re := by
  have adj : (centered (∑ j, bridgeRegion h j D))ᴴ =
      centered (∑ j, bridgeRegion h j (star D)) := by
    rw [centered, centered, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, ← normalizedTrace_conjTranspose, Matrix.conjTranspose_sum]
    simp only [bridgeRegion_conjTranspose]
  have pos : 0 < L := by omega
  rw [hsSquared, adj, centered_sum_bridgeRegion_mul h i, Complex.mul_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.natCast_re, mul_div_cancel_left₀ _ (by positivity)]

/-- The limiting variance per site exists along every sequence of growing
rings. The fixed local operator may be complex and need not be Hermitian. -/
theorem exists_tendsto_bridgeSum_variance {α : Type*} {l : Filter α} {len : α → ℕ}
    (grow : Tendsto len l atTop) (fits : ∀ x, m + 2 ≤ len x) :
    ∃ c : ℝ, Tendsto (fun x =>
      hsSquared (centered (∑ i, bridgeRegion (fits x) i D)) / len x) l (𝓝 c) := by
  let start : ∀ x, Fin (len x) := fun x => ⟨0, by have := fits x; omega⟩
  obtain ⟨c, hc⟩ := exists_tendsto_sum_bridgeCovariance (star D) D grow fits start
  exact ⟨c.re, ((Complex.continuous_re.tendsto c).comp hc).congr' (Eventually.of_forall fun x =>
    (hsSquared_centered_sum_bridgeRegion (fits x) (start x) D).symm)⟩

end
end Lean4QIntegrability.Blockade
