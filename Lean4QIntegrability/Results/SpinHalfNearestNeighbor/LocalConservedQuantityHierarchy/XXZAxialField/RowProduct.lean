module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Regularity
import Mathlib.Analysis.Matrix.Normed

/-! Cyclic changes of origin in the trace of an ordered row of auxiliary matrices. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux)

private theorem trace_rotate_once {N : ℕ} (f : Fin (N + 1) → Aux) :
    (List.ofFn (f ∘ finRotate (N + 1))).prod.trace = (List.ofFn f).prod.trace := by
  have cycle : List.ofFn (f ∘ finRotate (N + 1)) = List.ofFn (Fin.tail f) ++ [f 0] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp
    rfl
  rw [cycle, List.prod_append, List.prod_singleton, List.ofFn_succ (f := f), List.prod_cons]
  exact Matrix.trace_mul_comm _ _

/-- A cyclic change of origin preserves the trace in a finite noncommutative auxiliary row. -/
theorem trace_product_rotate {N : ℕ} (F : Fin (N + 1) → Aux) (k : ℕ) :
    (List.ofFn (F ∘ (finRotate (N + 1) ^ k))).prod.trace = (List.ofFn F).prod.trace := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    exact (trace_rotate_once (F ∘ (finRotate _ ^ k))).trans ih

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
