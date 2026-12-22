module

public import Lean4QIntegrability.Core.Blockade.Locality

/-! # Compressed translates of one density on periodic blockade chains -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {k m L : ℕ}

/-- The sum of all one-site translates, with the legal rows and columns
selected after summation. The density itself need not preserve legality. -/
def ringSum (h : k ≤ L) (D : Op (Fin 2) (Fin k)) : Phys .periodic L :=
  compress .periodic L (Chain.translationSum .periodic h D)

theorem ringSum_apply (h : k ≤ L) (D : Op (Fin 2) (Fin k)) (x y : Basis .periodic L) :
    ringSum h D x y = ∑ i : Fin L, Op.embed (Chain.shift i h) D x.val y.val := by
  simp only [ringSum, compress_apply, Chain.translationSum, Boundary.starts, Matrix.sum_apply]

theorem ringSum_local (h : k ≤ L) (D : Op (Fin 2) (Fin k)) :
    ringSum h D ∈ localSpace .periodic L k :=
  ⟨_, Chain.translationSum_mem_rangeLE h le_rfl D, rfl⟩

theorem ringSum_hermitian (h : k ≤ L) {D : Op (Fin 2) (Fin k)} (hd : D.IsHermitian) :
    (ringSum h D).IsHermitian :=
  compress_hermitian (Chain.translationSum_isHermitian .periodic h hd)

theorem ringSum_conjTranspose (h : k ≤ L) (D : Op (Fin 2) (Fin k)) :
    ringSum h D.conjTranspose = (ringSum h D).conjTranspose := by
  simp only [ringSum, Chain.translationSum, ← compress_conjTranspose,
    Matrix.conjTranspose_sum, Op.embed_conjTranspose]

theorem ringSum_add (h : k ≤ L) (D E : Op (Fin 2) (Fin k)) :
    ringSum h (D + E) = ringSum h D + ringSum h E := by
  simp only [ringSum, Chain.translationSum, Op.embed_add, Finset.sum_add_distrib, map_add]

theorem ringSum_sub (h : k ≤ L) (D E : Op (Fin 2) (Fin k)) :
    ringSum h (D - E) = ringSum h D - ringSum h E := by
  simp only [ringSum, Chain.translationSum, Op.embed_sub, Finset.sum_sub_distrib, map_sub]

theorem ringSum_smul (h : k ≤ L) (z : ℂ) (D : Op (Fin 2) (Fin k)) :
    ringSum h (z • D) = z • ringSum h D := by
  simp only [ringSum, Chain.translationSum, Op.embed_smul, ← Finset.smul_sum, map_smul]

theorem ringSum_one (h : k ≤ L) :
    ringSum h 1 = (L : ℂ) • (1 : Phys .periodic L) := by
  simp [ringSum, Chain.translationSum, Boundary.starts, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Extending a density to the right by identity factors does not change the sum. -/
theorem ringSum_pad (small : m ≤ k) (h : k ≤ L) (D : Op (Fin 2) (Fin m)) :
    ringSum h (Op.embed (Fin.castLEEmb small) D) = ringSum (small.trans h) D := by
  have he (i : Fin L) :
      (Fin.castLEEmb small).trans (Chain.shift i h) = Chain.shift i (small.trans h) := by
    ext
    rfl
  simp only [ringSum, Chain.translationSum, Op.embed_embed, he, Boundary.starts]

end
end Lean4QIntegrability.Blockade
