module

public import Lean4QIntegrability.Core.Blockade.BridgeEquiv
public import Lean4QIntegrability.Core.Blockade.BridgeTransport

/-! # Fixed offsets and flips under a change of ring length -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L M r : ℕ}

/-- Interior coordinate `j` has displacement `j - r` from the origin, interpreted cyclically. -/
def centeredSite (h : r + 1 < L / 2) (j : Fin (2 * r + 1)) : Fin L :=
  Chain.offset (centeredStart (by omega) (r + 1)) (j.val + 1)

theorem centeredSite_injective (h : r + 1 < L / 2) :
    Function.Injective (centeredSite h) := by
  intro j k eq
  let i := centeredStart (L := L) (by omega) (r + 1)
  have same := (Chain.shift i (by omega : 2 * r + 1 + 2 ≤ L)).injective
    (a₁ := j.succ.castSucc) (a₂ := k.succ.castSucc) eq
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val same))

theorem centeredSite_right (h : r + 1 < L / 2) {d : ℕ} (hd : d ≤ r) :
    centeredSite h ⟨r + d, by omega⟩ = ⟨d, by omega⟩ := by
  apply Fin.ext
  simp only [centeredSite, centeredStart, Chain.offset_val, Nat.zero_add, Nat.mod_add_mod]
  rw [show L - (r + 1) + (r + d + 1) = d + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem centeredSite_left (h : r + 1 < L / 2) {d : ℕ} (hd : d ≤ r) :
    centeredSite h ⟨r - d, by omega⟩ = Chain.offset ⟨0, by omega⟩ (L - d) := by
  apply Fin.ext
  simp only [centeredSite, centeredStart, Chain.offset_val, Nat.zero_add, Nat.mod_add_mod]
  rw [show L - (r + 1) + (r - d + 1) = L - d by omega]

theorem centeredSite_origin (h : r + 1 < L / 2) :
    centeredSite h ⟨r, by omega⟩ = ⟨0, by omega⟩ :=
  centeredSite_right h (Nat.zero_le _)

/-- Even rings give the same sublattice at a fixed offset, including
coordinates wrapped through the seam. -/
theorem centeredSite_even (h : r + 1 < L / 2) (even : Even L) (j : Fin (2 * r + 1)) :
    Even (centeredSite h j).val ↔ Even (j.val + r) := by
  rw [Nat.even_iff] at even
  simp only [Nat.even_iff, centeredSite, centeredStart, Chain.offset_val, Nat.zero_add,
    Nat.mod_add_mod]
  by_cases small : L - (r + 1) + (j.val + 1) < L
  · rw [Nat.mod_eq_of_lt small]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : L ≤ L - (r + 1) + (j.val + 1)),
    Nat.mod_eq_of_lt (by omega : L - (r + 1) + (j.val + 1) - L < L)]
  omega

/-- The one-site flip as an element of the centered star algebra. -/
def centeredBridgeFlip (h : r + 1 < L / 2) (j : Fin (2 * r + 1)) :
    centeredBridgeAlgebra L (r + 1) :=
  centeredBridgeEquiv h (fun a z => bridgeFlip a z j)

theorem centeredBridgeFlip_val (h : r + 1 < L / 2) (j : Fin (2 * r + 1)) :
    (centeredBridgeFlip h j).val = flip .periodic (centeredSite h j) := by
  rw [centeredBridgeFlip, centeredBridgeEquiv_apply, bridgeRegion_flip]
  rfl

theorem centeredBridgeFlip_origin (h : r + 1 < L / 2) :
    (centeredBridgeFlip h ⟨r, by omega⟩).val = flip .periodic ⟨0, by omega⟩ := by
  rw [centeredBridgeFlip_val, centeredSite_origin]

theorem centeredBridgeTransfer_flip (h : r + 1 < L / 2) (k : r + 1 < M / 2)
    (j : Fin (2 * r + 1)) :
    centeredBridgeTransfer h k (centeredBridgeFlip h j) = centeredBridgeFlip k j :=
  centeredBridgeTransfer_apply h k _

end
end Lean4QIntegrability.Blockade
