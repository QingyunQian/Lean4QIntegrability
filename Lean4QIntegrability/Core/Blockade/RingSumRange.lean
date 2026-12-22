module

public import Lean4QIntegrability.Core.Blockade.RingTranslate
public import Lean4QIntegrability.Core.Blockade.RingSumKernel

/-! # Physical locality of a translation sum is eventually independent of length -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L N r k : ℕ} {Q : Phys .periodic L}

/-- Summing all translates turns an arbitrary local operator with position-
dependent terms into the translation sum of one density of the same width. -/
theorem exists_ringSum_of_local [NeZero L] (fits : k ≤ L)
    (locality : Q ∈ localSpace .periodic L k) :
    ∃ D : Op (Fin 2) (Fin k), ringSum fits D = ∑ i, ringTranslate i Q := by
  obtain ⟨M, hM, rfl⟩ := locality
  induction hM using Submodule.span_induction with
  | mem M hm =>
    rcases hm with rfl | ⟨m, hm, mk, j, _, A, rfl⟩
    · refine ⟨1, ?_⟩
      simp [ringSum_one, ringTranslate_one, ← Nat.cast_smul_eq_nsmul ℂ]
    refine ⟨Op.embed (Fin.castLEEmb mk) A, ?_⟩
    rw [ringSum_pad]
    simp only [ringTranslate_embed, ringSum, Chain.translationSum, Boundary.starts, map_sum]
    exact (Equiv.sum_comp (Equiv.addRight j)
      (fun i => compress .periodic L (Op.embed (Chain.shift i hm) A))).symm
  | zero =>
    refine ⟨0, ?_⟩
    simp [ringSum, Chain.translationSum]
  | add M N _ _ ih₁ ih₂ =>
    obtain ⟨D, hd⟩ := ih₁
    obtain ⟨E, he⟩ := ih₂
    refine ⟨D + E, ?_⟩
    simp only [ringSum_add, hd, he, map_add, Finset.sum_add_distrib]
  | smul z M _ ih =>
    obtain ⟨D, hd⟩ := ih
    refine ⟨z • D, ?_⟩
    simp only [ringSum_smul, hd, map_smul, ← Finset.smul_sum]

/-- Invariance allows one to recover the operator itself, dividing the sum
over the entire rotation orbit by the nonzero ring length. -/
theorem exists_ringSum_of_invariant [NeZero L] (fits : k ≤ L)
    (locality : Q ∈ localSpace .periodic L k) (inv : ∀ i, ringTranslate i Q = Q) :
    ∃ D : Op (Fin 2) (Fin k), ringSum fits D = Q := by
  obtain ⟨D, hd⟩ := exists_ringSum_of_local fits locality
  refine ⟨(L : ℂ)⁻¹ • D, ?_⟩
  have nz : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [ringSum_smul, hd]
  simp only [inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ nz]

/-- A shorter representation, even one that starts out with coefficients
depending on position, exists at every large length if it exists at one. -/
theorem ringSum_local_iff (hl : 2 * k + 1 ≤ L) (hn : 2 * k + 1 ≤ N)
    (D : Op (Fin 2) (Fin k)) (r : ℕ) :
    ringSum (show k ≤ L by omega) D ∈ localSpace .periodic L r ↔
    ringSum (show k ≤ N by omega) D ∈ localSpace .periodic N r := by
  by_cases long : k ≤ r
  · exact iff_of_true (localSpace_mono long (ringSum_local _ D))
      (localSpace_mono long (ringSum_local _ D))
  suffices go : ∀ {M T : ℕ} (hm : 2 * k + 1 ≤ M) (ht : 2 * k + 1 ≤ T),
      ringSum (show k ≤ M by omega) D ∈ localSpace .periodic M r →
      ringSum (show k ≤ T by omega) D ∈ localSpace .periodic T r from
    ⟨go hl hn, go hn hl⟩
  intro M T hm ht small
  have : NeZero M := ⟨by omega⟩
  obtain ⟨E, he⟩ := exists_ringSum_of_invariant (show r ≤ M by omega) small
    (fun i => ringTranslate_ringSum _ i D)
  rw [(ringSum_eq_iff (by omega : r ≤ k) hm ht D E).mp he.symm]
  exact ringSum_local _ E

end
end Lean4QIntegrability.Blockade
