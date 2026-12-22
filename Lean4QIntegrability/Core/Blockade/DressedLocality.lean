module

public import Lean4QIntegrability.Core.Blockade.FlipCommutator
public import Lean4QIntegrability.Core.Blockade.SplitRatios

/-! # Bandwidth and distant blocks of a conjugated flip -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open Matrix MatrixPath

variable {L : ℕ} (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q)

include sep

/-- The single flip and the two conjugations each cost at most one block. -/
theorem hsLie_dressedFlip_banded (t : ℝ) (j : Fin L) :
    Banded (centeredBridgeBlocks L) 3 (hsLie (dressedFlip s t j)) := by
  rw [dressedFlip, hsLie_real_smul, hsLie_conjugate (flipExponential_isUnit s t),
    flipExponential_inv]
  have res := centeredBridgeBlocks_resolution L
  have h := ((hsAd_layer_banded s sep t).mul (hsLie_flip_banded j) res).mul
    (hsAd_layer_banded s sep (-t)) res
  unfold flipExponential
  intro i k far
  rw [Matrix.mul_smul, Matrix.smul_mul, h i k far, smul_zero]

/-- Small-radius input blocks vanish unless the flip is within one
additional site of the input radius. -/
theorem hsLie_dressedFlip_mul_block (t : ℝ) (j : Fin L) (r : Fin (L / 2 + 1))
    (left : r.val + 1 < j.val) (right : r.val + 1 < L - j.val) :
    hsLie (dressedFlip s t j) * centeredBridgeBlocks L r = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  obtain ⟨Q, hQ, eq⟩ := centeredBridgeBlocks_range r (Pi.single k 1)
  have inc := centeredBridgeAlgebra_conjugate_layer hQ s sep (-t)
  rw [neg_neg] at inc
  have zero := (centeredBridgeAlgebra_commute_flip inc j left right).symm.lie_eq
  rw [← Matrix.mulVec_mulVec, eq, Matrix.zero_mulVec, dressedFlip, hsLie_real_smul,
    hsLie_conjugate (flipExponential_isUnit s t), flipExponential_inv,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsAd_mulVec,
    flipExponential_inv, neg_neg, hsLie_mulVec]
  unfold flipExponential
  rw [zero, Matrix.vec_zero, Matrix.mulVec_zero, smul_zero]

/-- Taking adjoints reverses the layer parameter, so the same exclusion
holds for the output blocks. -/
theorem block_mul_hsLie_dressedFlip (t : ℝ) (j : Fin L) (r : Fin (L / 2 + 1))
    (left : r.val + 1 < j.val) (right : r.val + 1 < L - j.val) :
    centeredBridgeBlocks L r * hsLie (dressedFlip s t j) = 0 := by
  apply Matrix.conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_mul, ← hsLie_conjTranspose, dressedFlip_adjoint,
    ((centeredBridgeBlocks_resolution L).hermitian r).eq]
  exact hsLie_dressedFlip_mul_block s sep (-t) j r left right

end Lean4QIntegrability.Blockade
