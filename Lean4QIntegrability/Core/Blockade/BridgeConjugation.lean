module

public import Lean4QIntegrability.Core.Blockade.BridgeSites
public import Lean4QIntegrability.Core.Blockade.FlipExponential

/-! # Finite interval description of a conjugation by a separated flip layer -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {L r m : ℕ}

/-- The unital physical representation intertwines exponentials, including
when some sectors have no realization on the ring. -/
theorem bridgeRegion_exp (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m) :
    bridgeRegion h i (exp D) = exp (bridgeRegion h i D) := by
  let +nondep : NormedAlgebra ℚ (BridgeOperator m) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (bridgeRegionHom h i)
    (bridgeRegionHom h i).toAlgHom.toLinearMap.continuous_of_finiteDimensional D

/-- Interior labels selected by a layer, expressed in a fixed finite type. -/
def centeredLayerSites (h : r + 1 < L / 2) (s : Finset (Fin L)) : Finset (Fin (2 * r + 1)) :=
  Finset.univ.filter fun j => centeredSite h j ∈ s

/-- The fixed endpoint data of the layer on the selected interior labels. -/
def bridgeLayer (s : Finset (Fin m)) (t : ℝ) : BridgeOperator m :=
  exp ((t : ℂ) • (fun a z => ∑ j ∈ s, bridgeFlip a z j : BridgeOperator m))

theorem centeredBridgeEquiv_layer (h : r + 1 < L / 2)
    (s : Finset (Fin L)) (t : ℝ) :
    (centeredBridgeEquiv h (bridgeLayer (centeredLayerSites h s) t)).val =
      flipExponential (s.filter (fun p => ∃ j, centeredSite h j = p)) t := by
  rw [centeredBridgeEquiv_apply, bridgeLayer, bridgeRegion_exp, bridgeRegion_smul,
    bridgeRegion_sum_flip, Complex.coe_smul, flipExponential]
  congr 2
  refine Finset.sum_bij (fun j _ => centeredSite h j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j, rfl⟩
  · exact fun _ _ _ _ eq => centeredSite_injective h eq
  · intro p hp
    obtain ⟨mem, j, rfl⟩ := Finset.mem_filter.mp hp
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem⟩, rfl⟩
  exact fun _ _ => rfl

/-- The whole smaller arc is precisely the interior of the enlarged arc. -/
theorem centeredSite_shift (h : r + 1 + 1 < L / 2) (j : Fin (2 * r + 1 + 2)) :
    centeredSite h j = Chain.shift (centeredStart (by omega) (r + 1))
      (by omega : 2 * r + 1 + 2 ≤ L) j := by
  rw [← centeredStart_next _ (by omega : r + 1 + 1 ≤ L)]
  apply Fin.ext
  simp only [centeredSite, Chain.shift_apply, Chain.offset_val, Nat.mod_add_mod,
    Nat.add_right_comm _ 1 j.val, Nat.add_assoc]

private theorem cancel_outside {A B Q : Phys .periodic L}
    (unit : IsUnit B) (comm : Commute Q B) :
    A * B * Q * (A * B)⁻¹ = A * Q * A⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc A B Q, ← comm.eq, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ B B⁻¹,
    Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp unit), Matrix.mul_one]

private theorem outside_commute (h : r + 1 + 1 < L / 2)
    (Q : centeredBridgeAlgebra L (r + 1)) (s : Finset (Fin L)) (t : ℝ) :
    Commute Q.val (flipExponential (s.filter (fun p => ¬∃ j, centeredSite h j = p)) t) := by
  obtain ⟨Q, mem⟩ := Q
  rw [centeredBridgeAlgebra_succ (by omega)] at mem
  apply Commute.exp_right
  apply Commute.smul_right
  refine Commute.sum_right _ _ _ fun p hp => bridgeAlgebra_commute_flip _ _ mem p ?_
  intro j eq
  exact (Finset.mem_filter.mp hp).2 ⟨j, (centeredSite_shift h j).trans eq⟩

/-- Only labels of the original region can contribute. The surviving
conjugation on the enlarged region uses the same finite matrix at every
length realizing the chosen labels. -/
theorem centeredBridgeEquiv_conjugate (h : r + 1 + 1 < L / 2)
    (D : BridgeOperator (2 * r + 1)) (s : Finset (Fin L))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Chain.offset p 1 ≠ q) (t : ℝ) :
    (centeredBridgeEquiv h
      (bridgeLayer (centeredLayerSites h s) t * bridgeExtend D *
        bridgeLayer (centeredLayerSites h s) (-t))).val =
      flipExponential s t * (centeredBridgeEquiv (by omega : r + 1 < L / 2) D).val *
        (flipExponential s t)⁻¹ := by
  rw [map_mul, map_mul, centeredBridgeEquiv_extend]
  change (centeredBridgeEquiv h (bridgeLayer (centeredLayerSites h s) t)).val *
      (centeredBridgeEquiv (by omega : r + 1 < L / 2) D).val *
      (centeredBridgeEquiv h (bridgeLayer (centeredLayerSites h s) (-t))).val = _
  rw [centeredBridgeEquiv_layer, centeredBridgeEquiv_layer,
    flipExponential_split s sep (fun p => ∃ j, centeredSite h j = p) t,
    cancel_outside (flipExponential_isUnit _ _) (outside_commute h _ s t), flipExponential_inv]

end
end Lean4QIntegrability.Blockade
