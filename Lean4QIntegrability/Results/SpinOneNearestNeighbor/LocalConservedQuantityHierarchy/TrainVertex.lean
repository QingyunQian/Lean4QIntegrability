module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.VertexAnalysis
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainLadders
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Seven polynomial entries of a symmetric nineteen-vertex gate

Evaluation and coefficient extraction are linear. At the tangent
a nonzero ordinary hop or a nonzero pair conversion suffices for
both endpoint commutants to be trivial on traceless matrices.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix (Vertex)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Polynomial

structure Pack where
  a : Poly
  b : Poly
  d : Poly
  r : Poly
  q : Poly
  e : Poly
  l : Poly

namespace Pack

def read (w : Pack) (f : Poly → ℂ) : Vertex :=
  ⟨f w.a, f w.b, f w.d, f w.r, f w.q, f w.e, f w.l⟩

def gate (w : Pack) : Gate := Matrix.of fun s t =>
  w.l * C ((1 : Bond) s t) +
    ((w.a - w.l) * C ((Weights.mk 1 0 0 0 0 0).bond s t) +
    (w.b - w.l) * C ((Weights.mk 0 1 0 0 0 0).bond s t) +
    (w.d - w.l) * C ((Weights.mk 0 0 1 0 0 0).bond s t) +
    w.r * C ((Weights.mk 0 0 0 1 0 0).bond s t) +
    w.q * C ((Weights.mk 0 0 0 0 1 0).bond s t) +
    w.e * C ((Weights.mk 0 0 0 0 0 1).bond s t))

theorem evaluation (w : Pack) (z : ℂ) :
    specialize w.gate z = (w.read (eval z)).matrix := by
  rw [Vertex.matrix, Vertex.linear]
  ext s t
  simp [specialize, gate, read]

theorem coefficient (w : Pack) (i : ℕ) :
    PowerSeries.coeff i (series w.gate) = (w.read (fun p => p.coeff i)).matrix := by
  rw [Vertex.matrix, Vertex.linear]
  ext s t
  simp [series, gate, read, coeff_mul_C]

end Pack

def dilation (A : Vertex) (x : ℂ) : Vertex :=
  ⟨x * A.a, x * A.b, x * A.d, x * A.r, x * A.q, x * A.e, x * A.l⟩

def reflectV (A : Vertex) : Vertex :=
  ⟨star A.a, star A.b, star A.d, star A.r, star A.q, star A.e, star A.l⟩

theorem dilation_eq (A : Vertex) (x : ℂ) : (dilation A x).matrix = x • A.matrix := by
  rw [Vertex.matrix, Vertex.matrix, Vertex.linear, Vertex.linear (Weights.mk (A.a - A.l)
    (A.b - A.l) (A.d - A.l) A.r A.q A.e)]
  simp only [dilation]
  module

theorem adjoint_eq (A : Vertex) : A.matrix.conjTranspose = (reflectV A).matrix := by
  ext s t
  rw [Vertex.matrix, Vertex.matrix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  simp only [reflectV, Matrix.add_apply, Matrix.conjTranspose_apply, Weights.bond, Matrix.of_apply]
  generalize s 0 = i, s 1 = j, t 0 = k, t 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Weights.act]

theorem vertex_ladders (A : Vertex) (move : A.r ≠ 0 ∨ A.q ≠ 0) (x y : ℂ) (hx : x ≠ 0) :
    HokkyoNonintegrability.InjectiveInteraction (strictPart (x • A.matrix + y • (1 : Bond))) := by
  obtain ⟨z,ha,hb⟩ : ∃ z : ℂ, A.r + z * A.q ≠ 0 ∧ A.q + z * A.r ≠ 0 := by
    by_cases e : A.r + A.q = 0
    · have d : A.r - A.q ≠ 0 := by
        intro h
        rcases move with g|g
        · apply g
          linear_combination (e + h) / 2
        · apply g
          linear_combination (e - h) / 2
      refine ⟨-1, by simpa only [neg_one_mul, ← sub_eq_add_neg] using d, ?_⟩
      simpa only [neg_one_mul, ← sub_eq_add_neg] using sub_ne_zero.mpr (sub_ne_zero.mp d).symm
    exact ⟨1, by simpa using e, by simpa [add_comm] using e⟩
  have a := mul_ne_zero hx ha
  have b := mul_ne_zero hx hb
  apply Ladders.injective
  · refine ⟨_,_,_,_,z,a,b,a,b,?_,?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slice, Vertex.matrix, Weights.bond, Weights.act, raise, lower, funext_iff,
          Fin.forall_fin_succ] <;> ring
  · refine ⟨_,_,_,_,z,a,b,a,b,?_,?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slice, mirror, Vertex.matrix, Weights.bond, Weights.act, raise, lower, funext_iff,
          Fin.forall_fin_succ] <;> ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
