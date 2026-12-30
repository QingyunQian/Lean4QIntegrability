module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainTurn
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Leibniz rule for the auxiliary trace

Rotate the marked factors so that the derivative always occupies
the final vertex. Only the physical site labels then depend on the mark.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial

def dot (P : Gate) : Gate := P.map derivative

private theorem prod_rule (A C : Aux) :
    (A * C).map derivative = A.map derivative * C + A * C.map derivative := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    derivative_mul, Finset.sum_add_distrib]

def mark {N : ℕ} (F : Fin N → Aux) (i j : Fin N) : Aux :=
  if j = i then (F j).map derivative else F j

theorem prod_derivative {N : ℕ} (F : Fin N → Aux) :
    (List.ofFn F).prod.map derivative = ∑ i, (List.ofFn (mark F i)).prod := by
  induction N with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, prod_rule, Fin.sum_univ_succ, ih,
      Finset.mul_sum]
    congr 1
    · rw [List.ofFn_succ, List.prod_cons]
      simp [mark]
    · apply Finset.sum_congr rfl
      intro i _
      rw [List.ofFn_succ (f := mark F i.succ), List.prod_cons]
      unfold mark
      simp [Ne.symm i.succ_ne_zero]

theorem mark_rotate {N : ℕ} (F : Fin (N + 1) → Aux) (i : Fin (N + 1)) :
    (List.ofFn (mark F (turn i (Fin.last N)))).prod.trace =
      (List.ofFn (mark (F ∘ turn i) (Fin.last N))).prod.trace := by
  rw [← trace_turn (mark F (turn i (Fin.last N))) i.val]
  have eq : mark F (turn i (Fin.last N)) ∘ turn i = mark (F ∘ turn i) (Fin.last N) := by
    funext j
    simp [mark]
  exact congrArg (fun f => (List.ofFn f).prod.trace) eq

theorem final_mark (P : Gate) (m : ℕ) (s t : Config (m + 1)) :
    (List.ofFn (mark (fun i => vertex P (s i) (t i)) (Fin.last m))).prod =
      mono P (dot P) m s t := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, mono]
  simp only [mark, Fin.castSucc_ne_last, ↓reduceIte]
  rfl

theorem trace_derivative (P : Gate) (m : ℕ) (s t : Config (m + 1)) :
    derivative (mono P P m s t).trace =
      ∑ i : Fin (m + 1), (mono P (dot P) m (s ∘ turn i) (t ∘ turn i)).trace := by
  let F := fun i => vertex P (s i) (t i)
  rw [mono_all]
  change derivative (List.ofFn F).prod.trace = _
  rw [AddMonoidHom.map_trace, prod_derivative, Matrix.trace_sum]
  rw [← sum_turn (Fin.last m) (fun j => (List.ofFn (mark F j)).prod.trace)]
  apply Finset.sum_congr rfl
  intro i _
  rw [mark_rotate, ← final_mark]
  rfl

theorem marked_sum (P : Gate) (m k : ℕ) :
    ∑ i : Fin (m + 1), relabel i (inserted P (dot P) m k) =
      ((k + 1 : ℕ) : ℂ) • inserted P P m (k + 1) := by
  ext s t
  have eq := congrArg (fun p : Poly => p.coeff k) (trace_derivative P m s t)
  simp only [coeff_derivative, Polynomial.finsetSum_coeff] at eq
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, relabel_apply, inserted]
  rw [← eq, mul_comm, Nat.cast_succ]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
