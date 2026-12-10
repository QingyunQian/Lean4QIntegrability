module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.UniquePair
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TopShape
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BondRows
import Lean4QIntegrability.Knowledge.Pauli.Window

/-! The two descriptions of an overlapping slice identify its factors along
the ring. One complex scalar then describes all starting sites and middle letters. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor
open PlanarInPlane (crossTable)
open XYZZeroField (couplings triple cross)
open Chain (offset)

/-- If each pair of successive coefficient slices has a common middle factor,
the factor is a single multiple of the exchange throughout the ring. -/
public theorem ring_slices {N : ℕ} (size : 8 ≤ N) {p : Parameters} (hp : rankTwoDifferentKernels p)
    (T : Fin N → Pauli → Matrix (Fin 3) (Fin 3) ℂ)
    (localFactors : ∀ s, ∃ D : Matrix (Fin 3) (Fin 3) ℂ, ∀ u,
      T s u = couplings p * crossTable u * D ∧
      T (offset s 1) u = D * crossTable u * couplings p) :
    ∃ c : ℂ, ∀ s u, T s u = c • (couplings p * crossTable u * couplings p) := by
  classical
  have : NeZero N := ⟨by omega⟩
  choose D factor using localFactors
  have shared (s : Fin N) : ∃ c : ℂ, D s = c • couplings p ∧ D (offset s 1) = c • couplings p := by
    apply eq_smul_pair hp
    intro i e j
    rw [← cross_entry, ← cross_entry]
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j)
      ((factor s (axis e)).2.symm.trans (factor (offset s 1) (axis e)).1)
  have step (s : Fin N) : D (offset s 1) = D s := by
    obtain ⟨_, left, right⟩ := shared s
    exact right.trans left.symm
  have travel (j : ℕ) : D (offset 0 j) = D 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [← offset_add, step, ih]
  obtain ⟨c, hc, _⟩ := shared 0
  refine ⟨c, fun s u => ?_⟩
  have start : offset 0 s.val = s := Fin.ext (by simp [Nat.mod_eq_of_lt s.isLt])
  have same : D s = D 0 := start ▸ travel s.val
  rw [(factor s u).1, same, hc, Matrix.mul_smul]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
