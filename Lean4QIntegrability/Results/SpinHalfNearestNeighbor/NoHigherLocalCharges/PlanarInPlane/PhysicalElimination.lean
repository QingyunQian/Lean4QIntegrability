module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.InteriorRows

/-! Elimination of the all-Z interior block from conservation on the physical
periodic chain, with coefficient propagation and shape supplied by the
highest-range equation. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Chain (offset)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian)

private def epsUnit : Blockˣ where
  val := epsilon
  inv := -epsilon
  val_inv := by
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [epsilon, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [epsilon, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def corrections {N} (Q : Op (Fin 2) (Fin N)) (n t : ℕ) (s : Fin N) : Block :=
  if t = 0 then leftStub Q n s
  else if t = n + 1 then rightStub Q n s
  else midBlock Q (t - 1) (n - t) s

private theorem correct_left {N} (Q : Op (Fin 2) (Fin N)) (i j : ℕ) (s : Fin N) :
    corrections Q (i + j) i s = leftSource Q i j s := by
  cases i with
  | zero => simp [corrections, leftSource]
  | succ i =>
    have ne : i ≠ i + 1 + j := by omega
    simp [corrections, leftSource, ne]

private theorem correct_right {N} (Q : Op (Fin 2) (Fin N)) (i j : ℕ) (s : Fin N) :
    corrections Q (i + j) (i + 1) s = rightSource Q i j s := by
  cases j with
  | zero => simp [corrections, rightSource]
  | succ j =>
    simp [corrections, rightSource, show i + (j + 1) - (i + 1) = j by omega]

/-- After the highest-range equation restricts the source to its planar
block, the physical endpoint and single-Y projections force that block
to vanish at every site. -/
theorem physical_top_zero {N n} (hN : 2 * (n + 3) + 2 ≤ N) (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0) (hx : p.b 0 ≠ 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (shape : ∀ s, TopShapeAt Q n s)
    (move : ∀ s, (↑B * epsilon) * topBlock Q n (offset s 1) = topBlock Q n s * (epsilon * ↑B)) :
    ∀ s, topBlock Q n s = 0 := by
  have room : 2 * (n + 3) ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have onto : Function.Surjective (fun s : Fin N => offset s 1) := fun s =>
    ⟨s - Fin.ofNat N 1, by simp [offset_eq_add]⟩
  have hY : selectY * selectY = selectY := by
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [selectY, Matrix.mul_apply, Fin.sum_univ_two]
  apply zero_top_of_pauli_rows (fun s : Fin N => offset s 1) onto n (B * epsUnit) (epsUnit * B)
    selectY hY (p.b 0 : ℂ) (Complex.ofReal_ne_zero.mpr hx) (topBlock Q n) (corrections Q n) move
  · intro s
    exact first_endpoint_row room p B ex hy hQ s (shape s)
  · intro s
    simpa [corrections, epsUnit] using last_endpoint_row room p B ex hy hQ s (shape s)
  · intro t ht s
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [correct_left, correct_right]
    exact marked_interior_row room p B ex hy hQ s (shape s)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
