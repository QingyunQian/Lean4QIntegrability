module

public import Lean4QIntegrability.Core.Blockade.BridgeMap
public import Lean4QIntegrability.Core.Matrix.Symmetry

/-! # Transported logarithms in the fixed-endpoint algebra -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open MatrixPath

variable {L m : ℕ} (h : m + 2 ≤ L) (i : Fin L)

theorem bridgeRegion_flip (j : Fin m) :
    bridgeRegion h i (fun a z => bridgeFlip a z j) =
      flip .periodic (Chain.offset i (j.val + 1)) :=
  ((eq_bridgeRegion_iff h i _ _).mpr fun x => flip_bridgeInclusion h i x j).symm

/-- Sums over arbitrary subsets of the interior use precisely the
corresponding subset in each fixed-endpoint sector. -/
theorem bridgeRegion_sum_flip (s : Finset (Fin m)) :
    bridgeRegion h i (fun a z => ∑ j ∈ s, bridgeFlip a z j) =
      ∑ j ∈ s, flip .periodic (Chain.offset i (j.val + 1)) := by
  symm
  apply (eq_bridgeRegion_iff h i _ _).mpr
  intro x
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ => flip_bridgeInclusion h i x j

theorem bridgeRegion_hermitian {D : BridgeOperator m}
    (herm : ∀ a z, (D a z).IsHermitian) : (bridgeRegion h i D).IsHermitian := by
  have eq : star D = D := by
    funext a z
    exact (herm a z).eq
  rw [Matrix.IsHermitian, ← bridgeRegion_conjTranspose, eq]

/-- The transport and logarithm can both be computed on the finite
sector matrices before extending to the ring. -/
theorem bridgeRegion_transportedLog {D E : BridgeOperator m}
    (hd : ∀ a z, (D a z).IsHermitian) (he : ∀ a z, (E a z).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) :
    bridgeRegion h i (fun a z => transportedLog (D a z) (E a z) t ht) =
      transportedLog (bridgeRegion h i D) (bridgeRegion h i E) t ht := by
  symm
  apply (eq_bridgeRegion_iff h i _ _).mpr
  intro x
  exact intertwine_transportedLog (bridgeRegion_hermitian h i hd) (bridgeRegion_hermitian h i he)
    (hd _ _) (he _ _) (bridgeRegion_bridgeInclusion h i D x)
    (bridgeRegion_bridgeInclusion h i E x) t ht

/-- The two flip sets may overlap and need not cover the segment.
The same sector matrices work for all lengths and starting positions. -/
theorem bridgeRegion_transportedLog_flips (e o : Finset (Fin m)) (t : ℝ) (ht : 0 ≤ t) :
    bridgeRegion h i (fun a z => transportedLog (∑ j ∈ e, bridgeFlip a z j)
      (∑ j ∈ o, bridgeFlip a z j) t ht) =
      transportedLog (∑ j ∈ e, flip .periodic (Chain.offset i (j.val + 1)))
        (∑ j ∈ o, flip .periodic (Chain.offset i (j.val + 1))) t ht := by
  have herm (s : Finset (Fin m)) (a z : Fin 2) :
      (∑ j ∈ s, bridgeFlip a z j).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, (bridgeFlip_hermitian _ _ _).eq]
  rw [bridgeRegion_transportedLog h i (herm e) (herm o), bridgeRegion_sum_flip,
    bridgeRegion_sum_flip]

end
end Lean4QIntegrability.Blockade
