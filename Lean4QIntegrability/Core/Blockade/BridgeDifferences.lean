module

public import Lean4QIntegrability.Core.Blockade.BridgeCoordinates

/-! # Sector representatives of the orthogonal radius differences -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Physical

variable {L r : ℕ}

private theorem projection_zero (large : 2 ≤ L) (X : Phys .periodic L) :
    hprojMatrix (centeredBridgeSpace L 0) X = normalizedTrace X • (1 : Phys .periodic L) := by
  have mem : hprojMatrix (centeredBridgeSpace L 0) X ∈ centeredBridgeAlgebra L 0 :=
    hprojMatrix_mem (centeredBridgeSpace L 0) X
  rw [centeredBridgeAlgebra_zero large, StarSubalgebra.mem_bot] at mem
  obtain ⟨z, hz⟩ := mem
  rw [Algebra.algebraMap_eq_smul_one] at hz
  have one : (1 : Phys .periodic L) ∈ centeredBridgeSpace L 0 :=
    (centeredBridgeAlgebra L 0).one_mem
  have eq := hprojMatrix_pairing (centeredBridgeSpace L 0) X one
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul, ← hz] at eq
  let : Nonempty (Basis .periodic L) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
  have norm : normalizedTrace (z • (1 : Phys .periodic L)) = z := by
    simp [normalizedTrace, Matrix.trace_smul, Fintype.card_ne_zero]
  rw [← hz, ← eq, norm]

theorem centeredBridgeComponent_zero (large : 2 ≤ L) (X : Phys .periodic L) :
    centeredBridgeComponent 0 X = normalizedTrace X • (1 : Phys .periodic L) := by
  rw [← projection_zero large]
  apply Matrix.vec_inj.mp
  rw [centeredBridgeComponent_vec, centeredBridgeBlocks, hprojBlock_zero, hprojMatrix_vec]

theorem centeredBridgeComponent_succ (h : r < L / 2) (X : Phys .periodic L) :
    centeredBridgeComponent (Fin.succ ⟨r, h⟩) X =
      hprojMatrix (centeredBridgeSpace L (r + 1)) X - hprojMatrix (centeredBridgeSpace L r) X := by
  apply Matrix.vec_inj.mp
  rw [centeredBridgeComponent_vec, centeredBridgeBlocks, hprojBlock_succ, Matrix.sub_mulVec,
    Matrix.vec_sub, hprojMatrix_vec, hprojMatrix_vec]

/-- Sector representation of the radius `r+1` projection difference.
The initial scalar term uses the normalized trace. -/
def centeredDifferences (r : ℕ) (h : r + 1 < L / 2) (X : Phys .periodic L) :
    BridgeOperator (2 * r + 1) :=
  match r with
  | 0 => centeredCoordinates h X - normalizedTrace X • 1
  | n + 1 => centeredCoordinates h X -
      bridgeExtend (centeredCoordinates (by omega : n + 1 < L / 2) X)

theorem centeredDifferences_val (h : r + 1 < L / 2) (X : Phys .periodic L) :
    (centeredBridgeEquiv h (centeredDifferences r h X)).val =
      centeredBridgeComponent (Fin.succ ⟨r, by omega⟩) X := by
  rw [centeredBridgeComponent_succ]
  cases r with
  | zero =>
    rw [centeredDifferences, map_sub, map_smul, map_one, projection_zero (by omega)]
    change (centeredBridgeEquiv h (centeredCoordinates h X)).val -
      normalizedTrace X • (1 : Phys .periodic L) = _
    rw [centeredCoordinates_val]
  | succ n =>
    rw [centeredDifferences, map_sub, centeredBridgeEquiv_extend h]
    change (centeredBridgeEquiv h (centeredCoordinates h X)).val -
      (centeredBridgeEquiv (by omega : n + 1 < L / 2)
        (centeredCoordinates (by omega : n + 1 < L / 2) X)).val = _
    rw [centeredCoordinates_val, centeredCoordinates_val]

end
end Lean4QIntegrability.Blockade
