module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Endpoint

/-! At the additive negative endpoint, auxiliary spin reversal exchanges the
parallel and antiparallel weights and preserves the exchange weight. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin Aux)
open Matrix

private theorem flip_vertex (z : ℂ) (s t : Spin) :
    Pauli.X.matrix * vertex z t s = vertex (1-z) s t * Pauli.X.matrix := by
  ext a b
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;>
    simp [Pauli.matrix, vertex, weights, Matrix.mul_apply, Fin.sum_univ_two]

private theorem flip_row (z : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    Pauli.X.matrix * (List.ofFn fun i => vertex z (t i) (s i)).prod =
      (List.ofFn fun i => vertex (1-z) (s i) (t i)).prod * Pauli.X.matrix := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [← Matrix.mul_assoc, flip_vertex, Matrix.mul_assoc, ← Matrix.mul_assoc]
    have tail := ih (Fin.tail s) (Fin.tail t)
    change Pauli.X.matrix * (List.ofFn fun i : Fin N => vertex z (t i.succ) (s i.succ)).prod = _ at tail
    rw [Matrix.mul_assoc, tail, ← Matrix.mul_assoc]
    rfl

private theorem map_row (z : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    ((List.ofFn fun i => vertex z (s i) (t i)).prod).map (starRingEnd ℂ) =
      (List.ofFn fun i => vertex (star z) (s i) (t i)).prod := by
  induction N with
  | zero => simp [Matrix.map_one]
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons, Matrix.map_mul]
    have tail := ih (Fin.tail s) (Fin.tail t)
    change ((List.ofFn fun i : Fin N => vertex z (s i.succ) (t i.succ)).prod).map _ = _ at tail
    rw [tail]
    congr 1
    ext a b
    simp only [Matrix.map_apply, vertex, weights, map_add]
    split_ifs <;> simp

/-- On every ring, conjugate transposition takes the endpoint transfer at z to the
same transfer at 1−conj(z). No parity factor or exceptional spectral point is needed. -/
theorem transfer_conjTranspose (N : ℕ) (z : ℂ) :
    (transfer N z).conjTranspose = transfer N (1 - star z) := by
  ext s t
  have inv : Pauli.X.matrix * Pauli.X.matrix = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
  have e := congrArg (fun M : Aux => (Pauli.X.matrix * M).trace) (flip_row (star z) N s t)
  change (Pauli.X.matrix * (Pauli.X.matrix * _)).trace = (Pauli.X.matrix * (_ * Pauli.X.matrix)).trace at e
  rw [← Matrix.mul_assoc, inv, one_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, inv, one_mul] at e
  rw [← map_row] at e
  simpa only [transfer, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, Matrix.map_apply,
    star_sum, starRingEnd_apply] using e

/-- Every pair in the additive endpoint family commutes after taking either adjoint. -/
theorem transfer_commute_adjoint (N : ℕ) (u v : ℂ) :
    Commute (transfer N u) (transfer N v).conjTranspose := by
  rw [transfer_conjTranspose]
  exact transfer_commute N u (1 - star v)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
