module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainBraid
import Mathlib.Analysis.Complex.Basic

/-!
# Removing exceptional parameters by polynomial cancellation

Restrict the spectral pair to (zu,zv). The determinant of the
auxiliary intertwiner has value one at z=0. Cancel it as a polynomial,
then evaluate at z=1, including singular values of the intertwiner.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial

def detPoly (E : Gate) : Poly :=
  (Matrix.of fun i j : Pair => E ![i.1,i.2] ![j.1,j.2]).det

theorem eval_det (E : Gate) (z : ℂ) :
    eval z (detPoly E) = (fuse (specialize E z)).det := by
  change (evalRingHom z) (Matrix.of fun i j : Pair => E ![i.1,i.2] ![j.1,j.2]).det = _
  rw [RingHom.map_det]
  rfl

def ray (P : Gate) (m : ℕ) (u : ℂ) : Matrix (Config (m + 1)) (Config (m + 1)) Poly :=
  (matrixT P m).map (fun p => p.comp (X * C u))

theorem eval_ray (P : Gate) (m : ℕ) (u z : ℂ) :
    (ray P m u).map (evalRingHom z) = value P m (z * u) := by
  ext s t
  simp [ray, value, Polynomial.eval_comp, mul_comm u z]

def Spectral (P : Gate) : Prop :=
  ∀ u v : ℂ, ∃ E : Gate, specialize E 0 = 1 ∧
    ∀ z, Braid (specialize E z) (specialize P (z * u)) (specialize P (z * v))

theorem joint_of_braid (P : Gate) (spectral : Spectral P) (m : ℕ) (u v : ℂ) :
    Commute (value P m u) (value P m v) := by
  obtain ⟨E, start, braid⟩ := spectral u v
  have nz : detPoly E ≠ 0 := by
    intro h
    have e := eval_det E 0
    rw [h, eval_zero, start, fuse_one, Matrix.det_one] at e
    exact zero_ne_one e
  have same : ray P m u * ray P m v = ray P m v * ray P m u := by
    apply Matrix.ext
    intro s t
    apply mul_left_cancel₀ nz
    apply Polynomial.funext
    intro z
    rw [eval_mul, eval_mul, eval_det]
    have eq := congrArg (fun A : Endo (m + 1) => A s t) (from_braid (braid z) (m + 1))
    rw [← value_eq, ← value_eq, ← eval_ray, ← eval_ray] at eq
    simpa [Matrix.mul_apply, Polynomial.eval_finsetSum] using eq
  have eq := congrArg (fun A => Matrix.map A (evalRingHom (1 : ℂ))) same
  unfold Commute SemiconjBy
  simpa only [Matrix.map_mul, eval_ray, one_mul] using eq

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
