module

public import Lean4QIntegrability.Core.Blockade.SectionProjection
public import Lean4QIntegrability.Core.Matrix.BandCutoff

/-! # Local vectors, linear cutoffs and sharp radius truncations -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Filter Matrix MatrixPath Physical
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {L r N : ℕ}

/-- The local space corresponding to the projection index `r` has radius `r+1`. -/
def bridgeLocal (r L : ℕ) (v : HSFiber L) : Prop :=
  ∃ X ∈ centeredBridgeAlgebra L (r + 1), hsVector X = v

theorem bridgeLocal_vanish {v : HSFiber L} (hv : bridgeLocal r L v)
    (j : Fin (L / 2 + 1)) (far : r + 1 < j.val) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredBridgeBlocks L j) v = 0 := by
  obtain ⟨X, hX, rfl⟩ := hv
  rw [← hsVector_zero (L := L)]
  exact toEuclideanLin_hsVector _ (by rw [centeredBridgeBlocks_vanish hX j far, Matrix.vec_zero])

/-- The sum through label `N` is the full projection at that radius, even
when the terminal block is reached before the cutoff. -/
theorem centeredBridgeBlocks_sum_le (L N : ℕ) :
    (∑ j : Fin (L / 2 + 1) with j.val ≤ N, centeredBridgeBlocks L j) =
      hproj (centeredBridgeSpace L N) := by
  calc
    _ = ∑ j, hproj (centeredBridgeSpace L N) * centeredBridgeBlocks L j := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ =>
        (hproj_mul_block (centeredBridgeSpace_mono L) N j).symm
    _ = _ := by rw [← Finset.mul_sum, (centeredBridgeBlocks_resolution L).sum, Matrix.mul_one]

theorem bridgeLocal_iff_fixed (v : HSFiber L) :
    bridgeLocal r L v ↔ bridgeProjection r L v = v := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact bridgeProjection_fixed hX
  intro fixed
  let X := (hsVectorEquiv L).symm v
  have eq : hsVector X = v := (hsVectorEquiv L).apply_symm_apply _
  exact ⟨_, hprojMatrix_mem (centeredBridgeSpace L (r + 1)) X,
    (bridgeProjection_apply r X).symm.trans ((congrArg (bridgeProjection r L) eq).trans fixed)⟩

theorem bridgeLocal_of_vanish {v : HSFiber L}
    (hv : ∀ j : Fin (L / 2 + 1), r + 1 < j.val →
      Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredBridgeBlocks L j) v = 0) :
    bridgeLocal r L v := by
  rw [bridgeLocal_iff_fixed, bridgeProjection, ← centeredBridgeBlocks_sum_le,
    map_sum, _root_.sum_apply]
  have all : ∑ j, Matrix.toEuclideanCLM (𝕜 := ℂ) (centeredBridgeBlocks L j) v = v := by
    rw [← _root_.sum_apply, ← map_sum, (centeredBridgeBlocks_resolution L).sum, map_one]
    rfl
  refine Eq.trans ?_ all
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj out
  exact hv j (lt_of_not_ge fun le => out (Finset.mem_filter.mpr ⟨hj, le⟩))

theorem bridgeLocal_bandCutoff (hN : 0 < N) (v : HSFiber L) :
    bridgeLocal N L (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (bandCutoff (centeredBridgeBlocks L) N) v) := by
  apply bridgeLocal_of_vanish
  intro j far
  have act : Matrix.toEuclideanCLM (𝕜 := ℂ)
      (centeredBridgeBlocks L j * bandCutoff (centeredBridgeBlocks L) N) v = 0 := by
    rw [(centeredBridgeBlocks_resolution L).mul_bandCutoff_eq_zero hN (by omega),
      map_zero, _root_.zero_apply]
  rw [map_mul] at act
  exact act

private theorem approximable_scalarProjection {x : ∀ L, HSFiber L}
    (hx : PairingLimits evenLengths bridgeSections x) :
    Approximable evenLengths bridgeSections
      (fun L => Matrix.toEuclideanCLM (𝕜 := ℂ) (hproj (centeredBridgeSpace L 0)) (x L)) := by
  let one (L : ℕ) := hsVector (1 : Phys .periodic L)
  have mem : one ∈ bridgeSections := by
    refine mem_bridgeSections.mpr ⟨0, 1, ?_⟩
    filter_upwards [eventually_room 0] with L h
    exact ⟨h, by rw [map_one]; rfl⟩
  obtain ⟨z, hz⟩ := hx one mem
  refine ((Approximable.of_mem mem).smul_tendsto innerLimits_bridgeSections.bounded hz).congr ?_
  filter_upwards [eventually_room 0] with L h
  let X := (hsVectorEquiv L).symm (x L)
  have eq : hsVector X = x L := (hsVectorEquiv L).apply_symm_apply _
  have act : Matrix.toEuclideanCLM (𝕜 := ℂ) (hproj (centeredBridgeSpace L 0)) (hsVector X) =
      hsVector (centeredBridgeComponent 0 X) :=
    toEuclideanLin_hsVector _ (by rw [centeredBridgeComponent_vec, centeredBridgeBlocks,
      hprojBlock_zero])
  rw [← eq, act, centeredBridgeComponent_zero (by omega), hsVector_smul]
  unfold one
  rw [inner_hsVector, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Truncating through the scalar block or any positive radius preserves
norm approximation by common sections. -/
theorem approximable_centeredBridgeBlocks_sum {x : ∀ L, HSFiber L}
    (hx : Approximable evenLengths bridgeSections x) (N : ℕ) :
    Approximable evenLengths bridgeSections (fun L => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (∑ j : Fin (L / 2 + 1) with j.val ≤ N, centeredBridgeBlocks L j) (x L)) := by
  simp only [centeredBridgeBlocks_sum_le]
  cases N with
  | zero => exact approximable_scalarProjection (innerLimits_bridgeSections.tests hx)
  | succ r => exact approximable_bridgeProjection (innerLimits_bridgeSections.tests hx) r

end
end Lean4QIntegrability.Blockade
