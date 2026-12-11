module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.RowDerivative
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterRelabel

/-! Rotating a single marked vertex gives every term of the logarithmic
derivative. Its k - th Taylor coefficient is exactly the periodic sum of
translates of one k + 2 - site gate density. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
noncomputable section

private theorem cycleTrace {N : ℕ} (f : Fin (N + 1) → Matrix Spin Spin Series) (k : ℕ) :
    (List.ofFn (f ∘ (finRotate (N + 1) ^ k))).prod.trace = (List.ofFn f).prod.trace := by
  have once (v : Fin (N + 1) → Matrix Spin Spin Series) :
      (List.ofFn (v ∘ finRotate (N + 1))).prod.trace = (List.ofFn v).prod.trace := by
    have cycle : List.ofFn (v ∘ finRotate (N + 1)) = List.ofFn (Fin.tail v) ++ [v 0] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp
      rfl
    rw [cycle, List.prod_append, List.prod_singleton, List.ofFn_succ (f := v), List.prod_cons]
    exact Matrix.trace_mul_comm _ _
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; exact (once (f ∘ (finRotate _ ^ k))).trans ih

def rotate {N : ℕ} (k : ℕ) : OpSeries (N + 1) →+* OpSeries (N + 1) :=
  PowerSeries.map (XXX.siteRelabel (finRotate (N + 1) ^ k)).symm.toRingHom

private theorem rotate_closed {N : ℕ} (k : ℕ) (gates : Fin (N + 1) → OpSeries 2) :
    rotate k (close (cutProduct (N + 1) gates)) =
      close (cutProduct (N + 1) (gates ∘ (finRotate _ ^ k).symm)) := by
  let r := finRotate (N + 1) ^ k
  apply PowerSeries.ext
  intro d
  ext s t
  rw [rotate, coeff_map]
  change coeff d (close (cutProduct (N + 1) gates)) (s ∘ r) (t ∘ r) = _
  have row : (seriesRow gates (s ∘ r) (t ∘ r)).trace =
      (seriesRow (gates ∘ r.symm) s t).trace := by
    simpa only [seriesRow, Function.comp_def, Equiv.symm_apply_apply, r] using
      cycleTrace (fun i => gateVertex (gates (r.symm i)) (s i) (t i)) k
  simpa only [← close_cut, coeff_entry] using congrArg (coeff d) row

private theorem rotate_uniform {N : ℕ} (k : ℕ) (G : OpSeries 2) :
    rotate k (uniformRow G (N + 1)) = uniformRow G (N + 1) :=
  rotate_closed k (fun _ => G)

private theorem rotate_marked {N : ℕ} (k : ℕ) (G U : OpSeries 2) (i : Fin (N + 1)) :
    rotate k (markedRow G U i) = markedRow G U ((finRotate _ ^ k) i) := by
  rw [markedRow, rotate_closed, markedRow]
  congr 2
  funext j
  simp only [Function.comp_apply, oneMark, Equiv.eq_symm_apply]

private theorem orbit_sum {N : ℕ} {A : Type*} [AddCommMonoid A] (p : Fin (N + 1)) (f : Fin (N + 1) → A) :
    (∑ j : Fin (N + 1), f ((finRotate _ ^ j.val) p)) = ∑ j, f j := by
  have atSite (j : Fin (N + 1)) : (finRotate _ ^ j.val) p = finCycle p j := by
    change (finRotate _)^[j.val] p = _
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, finCycle_apply]
    exact add_comm p j
  simp_rw [atSite]
  exact Equiv.sum_comp (finCycle p) f

private theorem suffix_shift {k n : ℕ} (room : k ≤ n) :
    suffix (by omega : k + 2 ≤ n + 2) =
      Chain.shift (⟨n - k, by omega⟩ : Fin (n + 2)) (by omega : k + 2 ≤ n + 2) := by
  ext i
  change i.val + (n + 2-(k + 2)) = (n - k + i.val) % (n + 2)
  have := i.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact periodic translate - sum formula for the right logarithmic derivative. -/
theorem logarithmicDerivative_sum (G B : OpSeries 2) (reg : constantCoeff G = 1)
    (inv : G * B = 1) (rinv : B * G = 1) {n k : ℕ} (room : k ≤ n) (V : OpSeries (n + 2))
    (right : uniformRow G (n + 2) * V = 1) (left : V * uniformRow G (n + 2) = 1) :
    coeff k (physicalDerivative (uniformRow G (n + 2)) * V) =
      Chain.translationSum .periodic (by omega : k + 2 ≤ n + 2)
        (coeff k (markedCurrent G B (physicalDerivative G * B) k)) := by
  let U := physicalDerivative G
  let D := coeff k (markedCurrent G B (U * B) k)
  let a : Fin (n + 2) := ⟨n - k, by omega⟩
  let b := Fin.last (n + 1)
  have original : coeff k (markedRow G U b * V) = Op.embed (Chain.shift a (by omega : k + 2 ≤ n + 2)) D := by
    simpa only [suffix_shift room] using markedRow_local G U B reg inv rinv n k room V right
  have vfixed (j : ℕ) : rotate j V = V := by
    have eq := congrArg (rotate j) right
    rw [map_mul, rotate_uniform, map_one] at eq
    calc rotate j V = (V * uniformRow G (n + 2)) * rotate j V := by rw [left, one_mul]
         _ = V := by rw [mul_assoc, eq, mul_one]
  have atMark (j : Fin (n + 2)) :
      coeff k (markedRow G U ((finRotate _ ^ j.val) b) * V) =
        Op.embed (Chain.shift ((finRotate _ ^ j.val) a) (by omega : k + 2 ≤ n + 2)) D := by
    rw [← rotate_marked, ← vfixed j.val, ← map_mul]
    change coeff k (PowerSeries.map _ _) = _
    rw [coeff_map, original]
    exact XXX.recover_rotate_window j.val a _ D
  rw [uniformRow_derivative, Finset.sum_mul, map_sum]
  change (∑ i, coeff k (markedRow G U i * V)) = ∑ i, Op.embed (Chain.shift i _) D
  rw [← orbit_sum b (fun i => coeff k (markedRow G U i * V)), ← orbit_sum a (fun i => Op.embed (Chain.shift i _) D)]
  exact Finset.sum_congr rfl fun j _ => atMark j

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
