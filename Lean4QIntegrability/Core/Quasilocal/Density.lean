module

public import Lean4QIntegrability.Core.Physical.Thermodynamic
public import Lean4QIntegrability.Core.Physical.Translation

@[expose] public section

open Filter Topology

namespace Lean4QIntegrability.PhysicalChainFamily
noncomputable section

variable (H : PhysicalChainFamily .periodic)

/-- Densities are full-space matrices, chosen at every radius and allowed length. -/
abbrev DensityFamily := ∀ r L : ℕ, L ∈ H.sizes → Op (Fin H.dim) (Fin (2 * r + 1))

/-- For each fixed radius, the chosen representatives converge entrywise. -/
def DensityConverges (d : H.DensityFamily) : Prop :=
  ∀ r, ∃ D : Op (Fin H.dim) (Fin (2 * r + 1)), ∀ i j,
    Tendsto (fun L : H.sizes => d r L.val L.property i j) H.lengthFilter (𝓝 (D i j))

/-- Start at site `−r` modulo `L`, then embed in increasing order through site `r`. -/
def embedDensity (L : ℕ) (hL : L ∈ H.sizes) (r : ℕ) (hr : r < L / 2)
    (M : Op (Fin H.dim) (Fin (2 * r + 1))) : H.Phys L hL :=
  let start := Chain.offset ⟨0, H.positive L hL⟩ (L - r)
  H.compress L hL (Op.embed (Chain.shift start (by omega : 2 * r + 1 ≤ L)) M)

/-- The last radius is strictly smaller than the integer half-length. -/
def densitySum (d : H.DensityFamily) (L : ℕ) (hL : L ∈ H.sizes) : H.Phys L hL :=
  ∑ r : Fin (L / 2), H.embedDensity L hL r.val r.isLt (d r.val L hL)

def centeredPerSite (A : H.OperatorFamily) (L : ℕ) (hL : L ∈ H.sizes) : H.Phys L hL :=
  (L : ℂ)⁻¹ • Physical.centered (A L hL)

/-- Additive quasilocality. Both squared norm bounds use the physical trace after
compression. The constants and threshold are uniform in length and radius. -/
def QL (A : H.OperatorFamily) : Prop :=
  ∃ B : ℕ, ∃ K ρ : ℝ, ∃ d : H.DensityFamily,
    0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ H.DensityConverges d ∧
    (∀ L (hL : L ∈ H.sizes), B ≤ L →
      H.translationAverage L hL (H.centeredPerSite A L hL) = H.centeredPerSite A L hL) ∧
    (∀ L (hL : L ∈ H.sizes), B ≤ L → ∀ r (hr : r < L / 2),
      Physical.hsSquared (H.embedDensity L hL r hr (d r L hL)) ≤ K * ρ ^ r) ∧
    ∀ L (hL : L ∈ H.sizes), B ≤ L →
      Physical.hsSquared
        (H.centeredPerSite A L hL - H.translationAverage L hL (H.densitySum d L hL)) ≤
          K * ρ ^ (L / 2)

/-- Quasilocality alone permits a family with vanishing centered densities.
Thermodynamic independence excludes it by the separate variance test. -/
theorem ql_of_centered_zero {A : H.OperatorFamily} (zero : ∀ L hL, H.centeredPerSite A L hL = 0) :
    H.QL A := by
  have half : 0 < (1 / 2 : ℝ) := by norm_num
  refine ⟨0, 1, 1 / 2, fun _ _ _ => 0, zero_lt_one, half, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact fun _ => ⟨0, fun _ _ => tendsto_const_nhds⟩
  · intro L hL _
    simp [zero, translationAverage]
  · intro L hL _ r hr
    simp [embedDensity, Physical.hsSquared, Physical.normalizedTrace]
  · intro L hL _
    simp [zero, densitySum, embedDensity, translationAverage, Physical.hsSquared,
      Physical.normalizedTrace]

end
end Lean4QIntegrability.PhysicalChainFamily
