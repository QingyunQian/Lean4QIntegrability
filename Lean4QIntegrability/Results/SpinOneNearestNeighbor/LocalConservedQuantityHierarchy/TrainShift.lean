module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainSymmetry
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainQuadratic

/-!
# Hermitian tangents from a real scale and a real scalar shift
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.LocalConservedQuantityHierarchy (Satisfies)

theorem hermitian_shift {h : Bond} {x : ℝ} {y : ℂ} (hx : x ≠ 0)
    (hy : star y = y) (e : ((x : ℂ) • (h + y • (1 : Bond))).IsHermitian) :
    h.IsHermitian := by
  have ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have g := e.eq
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hy, Complex.star_def, Complex.conj_ofReal] at g
  exact add_right_cancel (smul_right_injective _ ne g)

theorem shifted_hierarchy {l d m : ℂ} {A : Bond} (q : Quadratic A l d m)
    (r : Ladders (centered A d)) (s : Ladders (mirror (centered A d))) (p : Parameters)
    {B : Bond} (gen : IsBondDensity (periodic.family p) B)
    {x : ℝ} (hx : x ≠ 0) (y : ℂ) (hy : star y = y)
    (e : B = (x : ℂ) • (centered A d + y • (1 : Bond))) :
    Satisfies (periodic.family p) := by
  have h : B.IsHermitian := gen.1
  rw [e] at h
  refine density_hierarchy (linear_regular _) (q.center.compatible (hermitian_shift hx hy h))
    p (linear_tangent _) (r.injective s) gen (x : ℂ) (x * y) ?_
  rw [e, smul_add, smul_smul]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
