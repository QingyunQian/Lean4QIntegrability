module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainVertex
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainSymmetry
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCayley
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matching a polynomial row to a physical interaction

An overall polynomial normalization changes the first derivative
by a scalar. A nonzero change of spectral speed rescales the tangent.
Both changes preserve the hierarchy.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy (Satisfies)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial (Weights)
open Polynomial

def firstOrder (A : Vertex) (x y : ℂ) : Vertex :=
  ⟨x * A.a + y, x * A.b + y, x * A.d + y, x * A.r, x * A.q, x * A.e, x * A.l + y⟩

def initial : Vertex := ⟨1,1,1,0,0,0,1⟩

theorem firstOrder_eq (A : Vertex) (x y : ℂ) :
    (firstOrder A x y).matrix = x • A.matrix + y • (1 : Bond) := by
  rw [Vertex.matrix, Vertex.matrix, Vertex.linear,
    Vertex.linear (Weights.mk
      (A.a - A.l) (A.b - A.l) (A.d - A.l) A.r A.q A.e)]
  simp only [firstOrder]
  module

theorem initial_eq : initial.matrix = 1 := by
  rw [Vertex.matrix, Vertex.linear]
  simp [initial]

theorem first_coeff (p : Poly) : p.coeff 1 = eval 0 (derivative p) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp

structure Realization (A : Vertex) : Prop where
  exhibit : ∃ (P : Gate) (x y : ℂ), regular P ∧ Compatible P ∧ x ≠ 0 ∧
    PowerSeries.coeff 1 (series P) = x • A.matrix + y • (1 : Bond)

theorem Realization.hierarchy {A : Vertex} (ok : Realization A)
    (move : A.r ≠ 0 ∨ A.q ≠ 0) (p : Parameters) {H : Bond}
    (gen : IsBondDensity (periodic.family p) H) (t w : ℂ)
    (e : H = t • (A.matrix + w • (1 : Bond))) :
    Satisfies (periodic.family p) := by
  obtain ⟨P,x,y,r,c,hx,d⟩ := ok.exhibit
  refine density_hierarchy r c p d (vertex_ladders A move x y hx) gen
    (t / x) (t * w - t / x * y) ?_
  rw [e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ t hx]
  module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
