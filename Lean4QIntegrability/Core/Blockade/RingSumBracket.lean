module

public import Lean4QIntegrability.Core.Blockade.RingSumKernel
public import Lean4QIntegrability.Core.Blockade.GuardedDensity
import Lean4QIntegrability.Core.Lattice.TranslationBracket
import Lean4QIntegrability.Core.Blockade.Commutator

/-! # A single finite-ring test for commutation of two compressed translation sums -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L N r k : ℕ}

/-- The two guard sites need no further assumption on the density. On legal
words their only effect on the compressed sum is a cyclic reindexing. -/
theorem ringSum_guardedDensity (h : r + 2 ≤ L) (A : Op (Fin 2) (Fin r)) :
    ringSum h (guardedDensity A) = ringSum (show r ≤ L by omega) A := by
  have : NeZero L := ⟨by omega⟩
  have he (i : Fin L) : Chain.offset i 1 = i + 1 := by
    apply Fin.ext
    change (i.val + 1) % L = (i.val + 1 % L) % L
    simp
  simp only [ringSum, Chain.translationSum, Boundary.starts, embed_guardedDensity, map_sum,
    compress_guardedBlock, he]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin L))
    (fun j => compress .periodic L (Op.embed (Chain.shift j (show r ≤ L by omega)) A))

private theorem guard_commute (h : r + 2 ≤ L) (A : Op (Fin 2) (Fin r)) :
    Commute (Chain.translationSum .periodic h (guardedDensity A)) (projector .periodic L) := by
  rw [commute_iff_eq, Chain.translationSum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [embed_guardedDensity, (guardedBlock_commute _ _ _).eq]

/-- Guard only the first operand before taking the full-space bracket.
The resulting density has no length dependence. -/
theorem lie_ringSum (hk : 1 ≤ k) (A : Op (Fin 2) (Fin r)) (D : Op (Fin 2) (Fin k)) :
    ∃ R : Op (Fin 2) (Fin (r+k+1)), ∀ L (h : r+k+1 ≤ L),
      ⁅ringSum (show r ≤ L by omega) A, ringSum (show k ≤ L by omega) D⁆ = ringSum h R := by
  have eq : r + k + 1 = r + 2 + k - 1 := by omega
  obtain ⟨R, bracket⟩ := Chain.lie_translationSum (by omega : 1 ≤ r+2) hk (guardedDensity A) D
  refine ⟨Op.embed (Fin.castLEEmb eq.ge) R, ?_⟩
  intro L h
  have hg : r + 2 ≤ L := by omega
  rw [ringSum_pad, ← ringSum_guardedDensity hg]
  unfold ringSum
  rw [← compress_lie_of_commute_left (guard_commute hg A), bracket L (by omega)]

/-- Two fixed compressed sums commute simultaneously on every ring above
the explicit width bound if they commute on any one of those rings. -/
theorem ringSum_commute_iff (hk : 1 ≤ k) (hl : 2 * (r + k + 1) + 1 ≤ L)
    (hn : 2 * (r + k + 1) + 1 ≤ N) (A : Op (Fin 2) (Fin r)) (D : Op (Fin 2) (Fin k)) :
    Commute (ringSum (show r ≤ L by omega) A) (ringSum (show k ≤ L by omega) D) ↔
    Commute (ringSum (show r ≤ N by omega) A) (ringSum (show k ≤ N by omega) D) := by
  obtain ⟨R, bracket⟩ := lie_ringSum hk A D
  have eq := ringSum_zero_iff hl hn R
  rwa [← bracket, ← bracket, Ring.lie_def, Ring.lie_def, sub_eq_zero, sub_eq_zero] at eq

end
end Lean4QIntegrability.Blockade
