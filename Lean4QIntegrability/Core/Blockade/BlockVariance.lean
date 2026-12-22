module

public import Lean4QIntegrability.Core.Blockade.BlockFrequency
public import Lean4QIntegrability.Core.Blockade.BridgeEmbedding
public import Lean4QIntegrability.Core.Physical.Thermodynamic
public import Lean4QIntegrability.Core.Matrix.Symmetry

/-! # Variance limit for a single fixed block

The two sets of interior flips can be arbitrary. With the exterior
frozen, their transported logarithm restricts to a matrix on the small
fixed-endpoint space. Averaging the diagonal of its square over blocks
gives the squared normalized Hilbert–Schmidt norm on the entire ring. -/

@[expose] public section

open Filter Topology

namespace Lean4QIntegrability.Blockade
noncomputable section

open MatrixPath

variable {m L : ℕ} (e o : Finset (Fin m)) (t : ℝ) (ht : 0 ≤ t)

/-- Real diagonal of the squared local transported logarithm. Illegal
labels are assigned zero and carry zero weight in every average. -/
def blockSquareEntry (p : Fin 2 × Bits m × Fin 2) : ℝ :=
  if ok : LegalBridge p.1 p.2.2 p.2.1 then
    let w : BridgeBasis m p.1 p.2.2 := ⟨p.2.1, ok⟩
    let B := transportedLog (∑ j ∈ e, bridgeFlip p.1 p.2.2 j)
      (∑ j ∈ o, bridgeFlip p.1 p.2.2 j) t ht
    ((B * B) w w).re
  else 0

/-- Squared Hilbert–Schmidt norm of one block normalized by the physical
dimension of the whole ring. Set to zero if the two boundary sites and
all interior sites do not fit as distinct sites. -/
def blockVariance (L : ℕ) : ℝ :=
  if m + 2 ≤ L then
    (periodicCount L : ℝ)⁻¹ • ∑ a, ∑ w : Bits m, ∑ z,
      (if LegalBridge a z w then bridgeCount (L - (m + 2)) z a else 0) •
        blockSquareEntry e o t ht (a, w, z)
  else 0

/-- Fixed finite sum giving the limiting squared norm of a single block. -/
def blockVarianceLimit : ℝ :=
  ∑ a, ∑ w : Bits m, ∑ z, blockWeight a w z • blockSquareEntry e o t ht (a, w, z)

theorem blockVariance_eq_average (h : m + 2 ≤ L) (i : Fin L) :
    blockVariance e o t ht L = (periodicCount L : ℝ)⁻¹ •
      ∑ x, blockSquareEntry e o t ht (blockLabel i m x) := by
  rw [blockVariance, ite_eq_left h, sum_blockLabel]
  simp only [blockCount_eq h]

theorem tendsto_blockVariance :
    Tendsto (blockVariance e o t ht) atTop (𝓝 (blockVarianceLimit e o t ht)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (tendsto_blockAverage (tendsto_add_atTop_nat 1) Fin.last m
    (blockSquareEntry e o t ht)).congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  exact (blockVariance_eq_average e o t ht (by omega) (Fin.last n)).symm

private theorem block_entry (h : m + 2 ≤ L) (i : Fin L) (x : Basis .periodic L) :
    let A := transportedLog
      (∑ j ∈ e, flip .periodic (Chain.offset i (j.val + 1)))
      (∑ j ∈ o, flip .periodic (Chain.offset i (j.val + 1))) t ht
    ((A * A) x x).re = blockSquareEntry e o t ht (blockLabel i m x) := by
  let a := x.val i
  let z := x.val (Chain.offset i (m + 1))
  let P (s : Finset (Fin m)) := ∑ j ∈ s, flip .periodic (Chain.offset i (j.val + 1))
  let Q (s : Finset (Fin m)) := ∑ j ∈ s, bridgeFlip a z j
  have hp (s : Finset (Fin m)) : (P s).IsHermitian := by
    simp only [Matrix.IsHermitian, P, Matrix.conjTranspose_sum, (flip_hermitian _).eq]
  have hq (s : Finset (Fin m)) : (Q s).IsHermitian := by
    simp only [Matrix.IsHermitian, Q, Matrix.conjTranspose_sum, (bridgeFlip_hermitian _ _ _).eq]
  have commute (s : Finset (Fin m)) : P s * bridgeInclusion h i x =
      bridgeInclusion h i x * Q s := by
    unfold P Q
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => flip_bridgeInclusion h i x j
  have log := intertwine_transportedLog (hp e) (hp o) (hq e) (hq o)
    (commute e) (commute o) t ht
  let A := transportedLog (P e) (P o) t ht
  let B := transportedLog (Q e) (Q o) t ht
  have sq : A * A * bridgeInclusion h i x = bridgeInclusion h i x * (B * B) := by
    change A * bridgeInclusion h i x = bridgeInclusion h i x * B at log
    rw [Matrix.mul_assoc, log, ← Matrix.mul_assoc, log, Matrix.mul_assoc]
  rw [blockSquareEntry, dite_eq_left (blockLabel_legal i m x)]
  exact congrArg Complex.re (bridgeInclusion_diagonal h i x sq)

/-- Moving the block along the ring does not change its squared norm.
The two sets of flips need neither be disjoint nor cover the block. -/
theorem hsSquared_transportedLog_block (h : m + 2 ≤ L) (i : Fin L) :
    Physical.hsSquared (transportedLog
      (∑ j ∈ e, flip .periodic (Chain.offset i (j.val + 1)))
      (∑ j ∈ o, flip .periodic (Chain.offset i (j.val + 1))) t ht) =
        blockVariance e o t ht L := by
  rw [blockVariance_eq_average e o t ht h i, Physical.hsSquared,
    (transportedLog_hermitian _ _ t ht).eq, Physical.normalizedTrace,
    Complex.div_natCast_re, Matrix.trace, Complex.re_sum, div_eq_inv_mul, smul_eq_mul]
  exact congrArg (fun s : ℝ => (periodicCount L : ℝ)⁻¹ * s)
    (Finset.sum_congr rfl fun x _ => block_entry e o t ht h i x)

theorem blockVariance_nonneg (L : ℕ) : 0 ≤ blockVariance e o t ht L := by
  by_cases h : m + 2 ≤ L
  · rw [← hsSquared_transportedLog_block e o t ht h (⟨0, by omega⟩ : Fin L)]
    exact Physical.hsSquared_nonneg _
  simp [blockVariance, h]

theorem blockVarianceLimit_nonneg : 0 ≤ blockVarianceLimit e o t ht :=
  ge_of_tendsto (tendsto_blockVariance e o t ht)
    (Eventually.of_forall (blockVariance_nonneg e o t ht))

end
end Lean4QIntegrability.Blockade
