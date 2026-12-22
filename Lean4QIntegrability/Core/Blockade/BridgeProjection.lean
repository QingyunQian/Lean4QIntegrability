module

public import Lean4QIntegrability.Core.Blockade.CenteredBridge
public import Lean4QIntegrability.Core.Matrix.HilbertBands

/-! # Bandwidth of conjugation on centered blockade regions -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L r : ℕ}

/-- Centered operator spaces in the physical matrix algebra. -/
abbrev centeredBridgeSpace (L r : ℕ) : Submodule ℂ (Phys .periodic L) :=
  (centeredBridgeAlgebra L r).toSubalgebra.toSubmodule

theorem centeredBridgeSpace_mono (L : ℕ) : Monotone (centeredBridgeSpace L) :=
  fun _ _ le _ h => centeredBridgeAlgebra_mono L le h

theorem centeredBridgeSpace_terminal (hr : L / 2 ≤ r) :
    centeredBridgeSpace L r = ⊤ := by
  rw [centeredBridgeSpace, centeredBridgeAlgebra_terminal hr]
  rfl

/-- One orthogonal block for every radius, including the final one. -/
abbrev centeredBridgeBlocks (L : ℕ) :=
  hprojBlock (centeredBridgeSpace L) (L / 2)

theorem centeredBridgeBlocks_resolution (L : ℕ) : BlockResolution (centeredBridgeBlocks L) :=
  hprojBlock_resolution (centeredBridgeSpace_mono L) (centeredBridgeSpace_terminal le_rfl)

/-- Every projected vector is the vectorization of an operator in the
corresponding centered region. -/
theorem centeredBridgeBlocks_range (j : Fin (L / 2 + 1))
    (v : Basis .periodic L × Basis .periodic L → ℂ) :
    ∃ Q ∈ centeredBridgeAlgebra L j.val, centeredBridgeBlocks L j *ᵥ v = Q.vec := by
  obtain ⟨Q, hQ, eq⟩ := hproj_range (centeredBridgeSpace L j.val) (centeredBridgeBlocks L j *ᵥ v)
  rw [Matrix.mulVec_mulVec, centeredBridgeBlocks, hproj_mul_block (centeredBridgeSpace_mono L),
    ite_eq_left le_rfl] at eq
  exact ⟨Q, hQ, eq⟩

/-- Operators supported at a smaller radius have no component in the
higher orthogonal block. -/
theorem centeredBridgeBlocks_vanish {Q : Phys .periodic L}
    (hQ : Q ∈ centeredBridgeAlgebra L r) (j : Fin (L / 2 + 1)) (far : r < j.val) :
    centeredBridgeBlocks L j *ᵥ Q.vec = 0 := by
  have fixed := (hproj_fixed_iff (centeredBridgeSpace L r) Q).mpr hQ
  rw [← fixed, Matrix.mulVec_mulVec, centeredBridgeBlocks,
    hprojBlock_mul_proj (centeredBridgeSpace_mono L), ite_eq_right (not_le.mpr far),
    Matrix.zero_mulVec]

/-- On any separated subset the exponential and its inverse are a
single layer. Real parameters make the conjugation self-adjoint in
Hilbert–Schmidt space. -/
theorem hsAd_layer_banded (s : Finset (Fin L))
    (separated : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q) (t : ℝ) :
    Banded (centeredBridgeBlocks L) 1 (hsAd (exp (t • ∑ j ∈ s, flip .periodic j))) := by
  have herm : (∑ j ∈ s, flip .periodic j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (flip_hermitian _).eq
  apply hprojBlock_hsAd_banded_of_hermitian (centeredBridgeSpace_mono L)
    (L / 2) 1 (herm.smul (IsSelfAdjoint.all t)).exp
  intro r X hX
  rw [← Matrix.exp_neg, ← neg_smul]
  exact centeredBridgeAlgebra_conjugate_layer hX s separated t

theorem hsAd_evenFlips_banded (even : Even L) (t : ℝ) :
    Banded (centeredBridgeBlocks L) 1 (hsAd (exp (t • evenFlips L))) := by
  let s := Finset.univ.filter (fun j : Fin L => Even j.val)
  have sub (j : Fin L) (hj : j ∈ s) := (Finset.mem_filter.mp hj).2
  have sep := separated_of_same_parity even s fun p hp q hq => iff_of_true (sub p hp) (sub q hq)
  simpa only [evenFlips, s, Finset.sum_filter] using hsAd_layer_banded s sep t

theorem hsAd_oddFlips_banded (even : Even L) (t : ℝ) :
    Banded (centeredBridgeBlocks L) 1 (hsAd (exp (t • oddFlips L))) := by
  let s := Finset.univ.filter (fun j : Fin L => ¬Even j.val)
  have sub (j : Fin L) (hj : j ∈ s) := (Finset.mem_filter.mp hj).2
  have sep := separated_of_same_parity even s fun p hp q hq => iff_of_false (sub p hp) (sub q hq)
  simpa only [oddFlips, s, Finset.sum_filter, ite_not] using hsAd_layer_banded s sep t

end
end Lean4QIntegrability.Blockade
