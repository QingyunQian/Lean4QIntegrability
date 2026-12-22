module

public import Lean4QIntegrability.Core.Blockade.CenteredBridge

/-! # Transport of a fixed centered algebra between rings

A positive radius strictly below the terminal radius leaves at least
one exterior site. Its four endpoint matrices are unique and independent
of the ring length. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {L M N r : ℕ}

/-- Sector coordinates of a centered algebra before its terminal layer. -/
def centeredBridgeEquiv (h : r + 1 < L / 2) :
    BridgeOperator (2 * r + 1) ≃⋆ₐ[ℂ] centeredBridgeAlgebra L (r + 1) := by
  let i := centeredStart (L := L) (by omega) (r + 1)
  have len : 2 * r + 1 + 2 ≤ L := by omega
  let f := (bridgeRegionHom len i).codRestrict (centeredBridgeAlgebra L (r + 1)) (by
    intro D
    rw [centeredBridgeAlgebra_succ h]
    exact ⟨D, rfl⟩)
  refine StarAlgEquiv.ofBijective f ⟨fun D E eq =>
    bridgeRegion_injective len i (by omega) (congrArg Subtype.val eq), ?_⟩
  rintro ⟨Q, hQ⟩
  rw [centeredBridgeAlgebra_succ h] at hQ
  obtain ⟨D, hD⟩ := (mem_bridgeAlgebra_iff len i Q).mp hQ
  exact ⟨D, Subtype.ext hD⟩

theorem centeredBridgeEquiv_apply (h : r + 1 < L / 2) (D : BridgeOperator (2 * r + 1)) :
    (centeredBridgeEquiv h D).val =
      bridgeRegion (by omega : 2 * r + 1 + 2 ≤ L) (centeredStart (by omega) (r + 1)) D :=
  rfl

theorem centeredBridgeEquiv_norm (h : r + 1 < L / 2) (D : BridgeOperator (2 * r + 1)) :
    ‖(centeredBridgeEquiv h D).val‖ = ‖D‖ := by
  rw [centeredBridgeEquiv_apply, bridgeRegion_norm _ _ _ (by omega)]

/-- Inclusion by a guard at each end agrees with the physical inclusion. -/
theorem centeredBridgeEquiv_extend (h : r + 1 + 1 < L / 2) (D : BridgeOperator (2 * r + 1)) :
    centeredBridgeEquiv h (bridgeExtend D) =
      StarSubalgebra.inclusion (centeredBridgeAlgebra_mono L (Nat.le_succ (r + 1)))
        (centeredBridgeEquiv (by omega : r + 1 < L / 2) D) := by
  apply Subtype.ext
  change (centeredBridgeEquiv h (bridgeExtend D)).val = (centeredBridgeEquiv (by omega : r + 1 < L / 2) D).val
  rw [centeredBridgeEquiv_apply, centeredBridgeEquiv_apply]
  have eq := bridgeRegion_extend (by omega : 2 * r + 1 + 2 + 2 ≤ L)
    (centeredStart (by omega) (r + 1 + 1)) D
  rw [centeredStart_next _ (by omega)] at eq
  exact eq

/-- The canonical star algebra equivalence between two realizations of
the same centered region. -/
def centeredBridgeTransfer (h : r + 1 < L / 2) (k : r + 1 < M / 2) :
    centeredBridgeAlgebra L (r + 1) ≃⋆ₐ[ℂ] centeredBridgeAlgebra M (r + 1) :=
  (centeredBridgeEquiv h).symm.trans (centeredBridgeEquiv k)

theorem centeredBridgeTransfer_apply (h : r + 1 < L / 2) (k : r + 1 < M / 2)
    (D : BridgeOperator (2 * r + 1)) :
    centeredBridgeTransfer h k (centeredBridgeEquiv h D) = centeredBridgeEquiv k D := by
  rw [centeredBridgeTransfer, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]

theorem centeredBridgeTransfer_norm (h : r + 1 < L / 2) (k : r + 1 < M / 2)
    (Q : centeredBridgeAlgebra L (r + 1)) :
    ‖(centeredBridgeTransfer h k Q).val‖ = ‖Q.val‖ := by
  obtain ⟨D, rfl⟩ := show ∃ D, centeredBridgeEquiv h D = Q from
    ⟨_, (centeredBridgeEquiv h).apply_symm_apply Q⟩
  rw [centeredBridgeTransfer_apply, centeredBridgeEquiv_norm, centeredBridgeEquiv_norm]

theorem centeredBridgeTransfer_trans (h : r + 1 < L / 2) (k : r + 1 < M / 2)
    (l : r + 1 < N / 2) (Q : centeredBridgeAlgebra L (r + 1)) :
    centeredBridgeTransfer k l (centeredBridgeTransfer h k Q) = centeredBridgeTransfer h l Q := by
  obtain ⟨D, rfl⟩ := show ∃ D, centeredBridgeEquiv h D = Q from
    ⟨_, (centeredBridgeEquiv h).apply_symm_apply Q⟩
  rw [centeredBridgeTransfer_apply, centeredBridgeTransfer_apply, centeredBridgeTransfer_apply]

/-- The two choices of order, enlargement and change of length, agree. -/
theorem centeredBridgeTransfer_inclusion (h : r + 1 + 1 < L / 2) (k : r + 1 + 1 < M / 2)
    (Q : centeredBridgeAlgebra L (r + 1)) :
    centeredBridgeTransfer h k
        (StarSubalgebra.inclusion (centeredBridgeAlgebra_mono L (Nat.le_succ (r + 1))) Q) =
      StarSubalgebra.inclusion (centeredBridgeAlgebra_mono M (Nat.le_succ (r + 1)))
        (centeredBridgeTransfer (by omega : r + 1 < L / 2) (by omega : r + 1 < M / 2) Q) := by
  have small : r + 1 < L / 2 := by omega
  obtain ⟨D, rfl⟩ := show ∃ D, centeredBridgeEquiv small D = Q from
    ⟨_, (centeredBridgeEquiv small).apply_symm_apply Q⟩
  rw [← centeredBridgeEquiv_extend h, centeredBridgeTransfer_apply, centeredBridgeTransfer_apply,
    centeredBridgeEquiv_extend k]

/-- Compatibility holds for any two interior radii. -/
theorem centeredBridgeTransfer_mono {s : ℕ} (le : r ≤ s)
    (h : s + 1 < L / 2) (k : s + 1 < M / 2) (Q : centeredBridgeAlgebra L (r + 1)) :
    centeredBridgeTransfer h k
        (StarSubalgebra.inclusion (centeredBridgeAlgebra_mono L (Nat.succ_le_succ le)) Q) =
      StarSubalgebra.inclusion (centeredBridgeAlgebra_mono M (Nat.succ_le_succ le))
        (centeredBridgeTransfer (by omega : r + 1 < L / 2) (by omega : r + 1 < M / 2) Q) := by
  induction le with
  | refl => rfl
  | @step n hn ih =>
    have a : n + 1 < L / 2 := by omega
    have b : n + 1 < M / 2 := by omega
    let F := StarSubalgebra.inclusion (centeredBridgeAlgebra_mono L (Nat.succ_le_succ hn))
    have eq := centeredBridgeTransfer_inclusion h k (F Q)
    unfold F at eq
    rw [ih a b] at eq
    exact eq

end
end Lean4QIntegrability.Blockade
