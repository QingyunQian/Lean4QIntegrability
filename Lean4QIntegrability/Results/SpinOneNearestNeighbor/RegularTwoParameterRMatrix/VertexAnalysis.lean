module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Vertex
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases

/-! # Entrywise analytic data for the nineteen-vertex matrix -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Vertex

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix.Norms.Operator

noncomputable section

theorem linear (w : Weights) :
    w.bond =
      w.a • (Weights.mk 1 0 0 0 0 0).bond + w.b • (Weights.mk 0 1 0 0 0 0).bond +
      w.d • (Weights.mk 0 0 1 0 0 0).bond + w.r • (Weights.mk 0 0 0 1 0 0).bond +
      w.q • (Weights.mk 0 0 0 0 1 0).bond + w.e • (Weights.mk 0 0 0 0 0 1).bond := by
  ext s t
  simp only [Weights.bond, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
  generalize t 0 = i, t 1 = j
  fin_cases i <;> fin_cases j <;> simp [Weights.act, mul_add, mul_ite] <;> ring

private theorem expand (A : Vertex) :
    A.matrix = A.l • (1 : Bond) +
      ((A.a - A.l) • (Weights.mk 1 0 0 0 0 0).bond +
        (A.b - A.l) • (Weights.mk 0 1 0 0 0 0).bond +
        (A.d - A.l) • (Weights.mk 0 0 1 0 0 0).bond +
        A.r • (Weights.mk 0 0 0 1 0 0).bond + A.q • (Weights.mk 0 0 0 0 1 0).bond +
        A.e • (Weights.mk 0 0 0 0 0 1).bond) := by
  rw [matrix, linear]

theorem analytic (A : ℂ → Vertex) (z : ℂ)
    (a : AnalyticAt ℂ (fun t => (A t).a) z) (b : AnalyticAt ℂ (fun t => (A t).b) z)
    (d : AnalyticAt ℂ (fun t => (A t).d) z) (r : AnalyticAt ℂ (fun t => (A t).r) z)
    (q : AnalyticAt ℂ (fun t => (A t).q) z) (e : AnalyticAt ℂ (fun t => (A t).e) z)
    (l : AnalyticAt ℂ (fun t => (A t).l) z) :
    AnalyticAt ℂ (fun t => (A t).matrix) z := by
  simp_rw [expand]
  exact (l.smul analyticAt_const).add (((((((a.sub l).smul analyticAt_const).add
    ((b.sub l).smul analyticAt_const)).add ((d.sub l).smul analyticAt_const)).add
    (r.smul analyticAt_const)).add (q.smul analyticAt_const)).add (e.smul analyticAt_const))

theorem tangent (A : ℂ → Vertex) (D : Vertex)
    (a : HasDerivAt (fun t => (A t).a) D.a 0) (b : HasDerivAt (fun t => (A t).b) D.b 0)
    (d : HasDerivAt (fun t => (A t).d) D.d 0) (r : HasDerivAt (fun t => (A t).r) D.r 0)
    (q : HasDerivAt (fun t => (A t).q) D.q 0) (e : HasDerivAt (fun t => (A t).e) D.e 0)
    (l : HasDerivAt (fun t => (A t).l) D.l 0) :
    HasDerivAt (fun t => (A t).matrix) D.matrix 0 := by
  simp_rw [expand]
  exact (l.smul_const _).add (((((((a.sub l).smul_const _).add
    ((b.sub l).smul_const _)).add ((d.sub l).smul_const _)).add
    (r.smul_const _)).add (q.smul_const _)).add (e.smul_const _))

theorem regular : (Vertex.mk 1 1 1 0 0 0 1).matrix = 1 := by
  rw [expand]
  simp

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Vertex
