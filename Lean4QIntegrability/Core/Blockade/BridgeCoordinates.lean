module

public import Lean4QIntegrability.Core.Blockade.BridgeEquiv
public import Lean4QIntegrability.Core.Blockade.BridgeComponents
public import Lean4QIntegrability.Core.Blockade.BridgeTrace
public import Lean4QIntegrability.Core.Matrix.ProjectionMatrix

/-! # Coordinates of a cumulative centered projection from local pairings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Physical

variable {L m r : ℕ}

/-- One matrix unit in one endpoint sector. -/
def bridgeUnit (a z : Fin 2) (u v : BridgeBasis m a z) : BridgeOperator m :=
  Pi.single a (Pi.single z (Matrix.single u v (1 : ℂ)))

theorem normalizedTrace_bridgeUnit (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m)
    (a z : Fin 2) (u v : BridgeBasis m a z) :
    normalizedTrace ((bridgeRegion h i (bridgeUnit a z u v))ᴴ * bridgeRegion h i D) =
      (bridgeTraceWeight L m a z : ℂ) * D a z u v := by
  rw [← bridgeRegion_conjTranspose, ← bridgeRegion_mul, normalizedTrace_bridgeRegion,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [bridgeUnit, Matrix.star_eq_conjTranspose, Matrix.trace_single_mul]
    intro c _ ne
    simp [bridgeUnit, Pi.single_eq_of_ne ne]
  intro b _ ne
  simp [bridgeUnit, Pi.single_eq_of_ne ne]

theorem bridgeTraceWeight_pos (room : m + 3 ≤ L) (a z : Fin 2) :
    0 < bridgeTraceWeight L m a z := by
  rw [bridgeTraceWeight, bridgeCount_eq_fib, periodicCount_eq_fib]
  apply div_pos
  · exact Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  exact Nat.cast_pos.mpr (Nat.add_pos_right _ (Nat.fib_pos.mpr (by omega)))

/-- Coordinates of the whole cumulative projection, before subtracting
the smaller radius. -/
def centeredCoordinates (h : r + 1 < L / 2) (X : Phys .periodic L) :
    BridgeOperator (2 * r + 1) :=
  (centeredBridgeEquiv h).symm
    ⟨hprojMatrix (centeredBridgeSpace L (r + 1)) X, hprojMatrix_mem (centeredBridgeSpace L (r + 1)) X⟩

theorem centeredCoordinates_val (h : r + 1 < L / 2) (X : Phys .periodic L) :
    (centeredBridgeEquiv h (centeredCoordinates h X)).val =
      hprojMatrix (centeredBridgeSpace L (r + 1)) X := by
  rw [centeredCoordinates, StarAlgEquiv.apply_symm_apply]

/-- A single normalized pairing recovers a projected entry. Normalizing
by the total endpoint probability would introduce an extra dimension factor. -/
theorem centeredCoordinates_apply (h : r + 1 < L / 2) (X : Phys .periodic L)
    (a z : Fin 2) (u v : BridgeBasis (2 * r + 1) a z) :
    centeredCoordinates h X a z u v =
      normalizedTrace ((centeredBridgeEquiv h (bridgeUnit a z u v)).valᴴ * X) /
        (bridgeTraceWeight L (2 * r + 1) a z : ℂ) := by
  have nz := Complex.ofReal_ne_zero.mpr
    (bridgeTraceWeight_pos (by omega : 2 * r + 1 + 3 ≤ L) a z).ne'
  have mem : (centeredBridgeEquiv h (bridgeUnit a z u v)).val ∈
      centeredBridgeSpace L (r + 1) := (centeredBridgeEquiv h _).property
  rw [← hprojMatrix_pairing _ X mem, ← centeredCoordinates_val h X,
    centeredBridgeEquiv_apply, centeredBridgeEquiv_apply,
    normalizedTrace_bridgeUnit, mul_div_cancel_left₀ _ nz]

end
end Lean4QIntegrability.Blockade
