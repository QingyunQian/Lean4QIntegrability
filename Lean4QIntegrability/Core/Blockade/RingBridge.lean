module

public import Lean4QIntegrability.Core.Blockade.RingSum
public import Lean4QIntegrability.Core.Blockade.BridgeExtend

/-! # Writing a compressed translation sum in fixed endpoint sectors -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {k L : ℕ}

/-- Placing a guard at each end restricts the density to legal sectors.
The extra one-site shift permutes the starting positions of the sum.
There is no requirement that the original density preserve legality. -/
theorem ringSum_eq_sum_bridgeRegion (fit : k + 2 ≤ L) (D : Op (Fin 2) (Fin k)) :
    ringSum (by omega : k ≤ L) D = ∑ i : Fin L, bridgeRegion fit i (bridgeRestrict D) := by
  let : NeZero L := ⟨by omega⟩
  have step (i : Fin L) : Chain.offset i 1 = i + 1 := by
    apply Fin.ext
    change (i.val + 1) % L = (i.val + 1 % L) % L
    rw [Nat.add_mod_mod]
  simp only [ringSum, Chain.translationSum, Boundary.starts, map_sum, bridgeRegion_restrict, step]
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin L))
    (fun i => compress .periodic L (Op.embed (Chain.shift i (by omega : k ≤ L)) D))).symm



end
end Lean4QIntegrability.Blockade
