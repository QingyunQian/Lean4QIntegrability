module

public import Lean4QIntegrability.Core.Blockade.GuardedDensity
public import Lean4QIntegrability.Core.Physical.Preserving

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

namespace PhysicalChainFamily

variable (H : PhysicalChainFamily .periodic)

/-- Place a chosen density on the full chain before compression. -/
def densityRepresentative (d : H.DensityFamily) (L : ℕ) (hL : L ∈ H.sizes)
    (r : ℕ) (hr : r < L / 2) : Op (Fin H.dim) (Fin L) :=
  let start := Chain.offset ⟨0, H.positive L hL⟩ (L - r)
  Op.embed (Chain.shift start (by omega : 2 * r + 1 ≤ L)) (d r L hL)

theorem compress_densityRepresentative (d : H.DensityFamily) (L : ℕ) (hL : L ∈ H.sizes)
    (r : ℕ) (hr : r < L / 2) :
    H.compress L hL (H.densityRepresentative d L hL r hr) =
      H.embedDensity L hL r hr (d r L hL) := rfl

/-- Each chosen full-chain representative commutes with the physical projector
at all radii used in the sum. -/
def PreservingDensities (d : H.DensityFamily) : Prop :=
  ∀ L hL r (hr : r < L / 2),
    Commute (H.densityRepresentative d L hL r hr) (Physical.projector (H.J L hL))

theorem PreservingDensities.mem_preservingLocality {H : PhysicalChainFamily .periodic}
    {d : H.DensityFamily} (h : H.PreservingDensities d)
    (L : ℕ) (hL : L ∈ H.sizes) (r : ℕ) (hr : r < L / 2) :
    H.embedDensity L hL r hr (d r L hL) ∈ (H.preservingLocality L hL).space (2 * r + 1) := by
  refine (H.mem_preservingLocality L hL).mpr
    ⟨H.densityRepresentative d L hL r hr, ?_, h L hL r hr, rfl⟩
  exact Chain.embed_shift_mem_rangeLE (by omega : 2 * r + 1 ≤ L) le_rfl (Finset.mem_univ _) _

end PhysicalChainFamily

namespace BlockadeFamily

variable (H : BlockadeFamily .periodic) (d : H.toPhysical.DensityFamily)

/-- The enlarged density commutes with the periodic blockade projector even when
the original representative does not preserve the physical subspace. -/
theorem guardedDensities_preserving :
    H.toPhysical.PreservingDensities (H.guardedDensities d) := by
  intro L hL r hr
  let start := Chain.offset ⟨0, H.positive L hL⟩ (L - r)
  cases r with
  | zero =>
    change Commute (Op.embed (Chain.shift start (by omega : 1 ≤ L)) (0 : Op (Fin 2) (Fin 1)))
      (Blockade.projector .periodic L)
    rw [Op.embed_zero]
    exact Commute.zero_left _
  | succ r =>
    let M : Op (Fin 2) (Fin (2 * r + 1)) := d r L hL
    have fits : (2 * r + 1) + 2 ≤ L := by omega
    change Commute (Op.embed (Chain.shift start fits) (Blockade.guardedDensity M))
      (Blockade.projector .periodic L)
    rw [Blockade.embed_guardedDensity]
    exact Blockade.guardedBlock_commute _ _ _

theorem guardedDensities_shift :
    H.toPhysical.ShiftedDensities d (H.guardedDensities d) := by
  constructor
  · intro L hL hr
    simp [PhysicalChainFamily.embedDensity, guardedDensities]
  intro L hL r hr
  let origin : Fin L := ⟨0, H.positive L hL⟩
  let start := Chain.offset origin (L - (r + 1))
  have first : Chain.offset start 1 = Chain.offset origin (L - r) := by
    apply Fin.ext
    unfold start
    rw [Chain.offset_val, Chain.offset_val, Chain.offset_val, Nat.mod_add_mod]
    congr 1
    omega
  let M : Op (Fin 2) (Fin (2 * r + 1)) := d r L hL
  have fits : (2 * r + 1) + 2 ≤ L := by omega
  refine (H.toPhysical_compress L hL
    (Op.embed (Chain.shift start fits) (Blockade.guardedDensity M))).trans ?_
  rw [Blockade.embed_guardedDensity start fits M, Blockade.compress_guardedBlock, first]
  exact (H.toPhysical_compress L hL (Op.embed
    (Chain.shift (Chain.offset origin (L - r)) (by omega : 2 * r + 1 ≤ L)) M)).symm

variable {d}

/-- A periodic blockade expansion keeps its exponent. The new remainder includes
the translation average of the last old layer below the half-ring cutoff. -/
theorem guardedDensities_expansion {A : H.toPhysical.OperatorFamily} {B : ℕ} {K ρ : ℝ}
    (h : H.toPhysical.DensityExpansion A B K ρ d) :
    H.toPhysical.DensityExpansion A (max B 2) (4 * K / ρ) ρ (H.guardedDensities d) :=
  h.shift H.toPhysical_shiftInvariant (H.guardedDensities_shift d)
    (H.guardedDensities_converge h.2.2.2.1)

/-- For the periodic blockade, additive quasilocality can always be witnessed by
projector-commuting full-chain representatives. No ambient conservation law is asserted. -/
theorem ql_iff_preserving (A : H.toPhysical.OperatorFamily) :
    H.toPhysical.QL A ↔ ∃ B K ρ d, H.toPhysical.DensityExpansion A B K ρ d ∧
      H.toPhysical.PreservingDensities d := by
  rw [PhysicalChainFamily.ql_iff_densityExpansion]
  constructor
  · rintro ⟨B, K, ρ, d, expansion⟩
    exact ⟨max B 2, 4 * K / ρ, ρ, H.guardedDensities d, H.guardedDensities_expansion expansion,
      H.guardedDensities_preserving d⟩
  · rintro ⟨B, K, ρ, d, expansion, _⟩
    exact ⟨B, K, ρ, d, expansion⟩

end BlockadeFamily
end
end Lean4QIntegrability
