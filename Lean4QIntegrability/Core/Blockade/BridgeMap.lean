module

public import Lean4QIntegrability.Core.Blockade.BridgeAlgebra
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Group.Pi.Units

/-! # The fixed-endpoint algebra on a periodic blockade chain -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L m : ℕ} (h : m + 2 ≤ L) (i : Fin L) (D E : BridgeOperator m)

theorem bridgeRegion_zero : bridgeRegion h i 0 = 0 := by
  symm
  apply (eq_bridgeRegion_iff h i _ _).mpr
  intro x
  rw [Matrix.zero_mul]
  exact (Matrix.mul_zero _).symm

theorem bridgeRegion_one : bridgeRegion h i 1 = 1 := by
  symm
  apply (eq_bridgeRegion_iff h i _ _).mpr
  intro x
  rw [Matrix.one_mul]
  exact (Matrix.mul_one _).symm

theorem bridgeRegion_add :
    bridgeRegion h i (D + E) = bridgeRegion h i D + bridgeRegion h i E := by
  symm
  apply (eq_bridgeRegion_iff h i _ _).mpr
  intro x
  rw [Matrix.add_mul, bridgeRegion_bridgeInclusion, bridgeRegion_bridgeInclusion]
  exact (Matrix.mul_add _ _ _).symm

theorem bridgeRegion_smul (c : ℂ) : bridgeRegion h i (c • D) = c • bridgeRegion h i D := by
  symm
  apply (eq_bridgeRegion_iff h i _ _).mpr
  intro x
  rw [Matrix.smul_mul, bridgeRegion_bridgeInclusion]
  exact (Matrix.mul_smul _ _ _).symm

/-- Multiplication sums only over legal words in the same sector. -/
theorem bridgeRegion_mul :
    bridgeRegion h i (D * E) = bridgeRegion h i D * bridgeRegion h i E := by
  symm
  apply (eq_bridgeRegion_iff h i _ _).mpr
  intro x
  rw [Matrix.mul_assoc, bridgeRegion_bridgeInclusion, ← Matrix.mul_assoc,
    bridgeRegion_bridgeInclusion, Matrix.mul_assoc]
  rfl

theorem bridgeDensity_conjTranspose :
    bridgeDensity (star D) = (bridgeDensity D).conjTranspose := by
  ext x y
  simp only [bridgeDensity, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases eq : x 0 = y 0 ∧ x (Fin.last (m + 1)) = y (Fin.last (m + 1))
  · rw [ite_eq_left eq, ite_eq_left ⟨eq.1.symm, eq.2.symm⟩, eq.1, eq.2]
    simp only [bridgeEntry]
    split_ifs
    · rfl
    · exfalso; tauto
    · exfalso; tauto
    · exact (star_zero _).symm
  rw [ite_eq_right eq, ite_eq_right (fun h => eq ⟨h.1.symm, h.2.symm⟩), star_zero]

theorem bridgeRegion_conjTranspose :
    bridgeRegion h i (star D) = (bridgeRegion h i D).conjTranspose := by
  rw [bridgeRegion, bridgeDensity_conjTranspose, ← Op.embed_conjTranspose,
    compress_conjTranspose, bridgeRegion]

/-- The full-space extension by zero need not preserve the identity.
Compression gives a unital star algebra homomorphism on the physical ring. -/
def bridgeRegionHom : BridgeOperator m →⋆ₐ[ℂ] Phys .periodic L where
  toFun := bridgeRegion h i
  map_zero' := bridgeRegion_zero h i
  map_one' := bridgeRegion_one h i
  map_add' := bridgeRegion_add h i
  map_mul' := bridgeRegion_mul h i
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      bridgeRegion_smul, bridgeRegion_one]
  map_star' := bridgeRegion_conjTranspose h i

@[simp] theorem bridgeRegionHom_apply : bridgeRegionHom h i D = bridgeRegion h i D := rfl

theorem bridgeRegion_isUnit (unit : ∀ a z, IsUnit (D a z)) : IsUnit (bridgeRegion h i D) :=
  IsUnit.map (bridgeRegionHom h i) (show IsUnit D from
    Pi.isUnit_iff.mpr fun a => Pi.isUnit_iff.mpr (unit a))

theorem bridgeRegion_inv (unit : ∀ a z, IsUnit (D a z)) :
    (bridgeRegion h i D)⁻¹ = bridgeRegion h i (fun a z => (D a z)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [← bridgeRegion_mul, ← bridgeRegion_one h i]
  congr 1
  funext a z
  exact Matrix.nonsing_inv_mul (D a z) ((D a z).isUnit_iff_isUnit_det.mp (unit a z))

end
end Lean4QIntegrability.Blockade
