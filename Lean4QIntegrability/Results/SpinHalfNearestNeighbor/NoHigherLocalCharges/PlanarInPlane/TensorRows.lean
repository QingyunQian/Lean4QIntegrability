module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.LetterRows
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TopShape

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Chain (offset)

/-- The coefficient table of a physical charge at a given interval and interior word. -/
noncomputable def endpointTable {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (m : List Pauli) :
    Matrix (Fin 3) (Fin 3) ℂ := fun i j => listCoeff Q s (axis i :: (m ++ [axis j]))

theorem listCoeff_zero_long {N k} {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N k) (s : Fin N)
    (x y : Pauli) (m : List Pauli) (hx : x ≠ .I) (hy : y ≠ .I)
    (len : k ≤ m.length + 1) (room : m.length + 2 + k ≤ N) :
    listCoeff Q s (x :: (m ++ [y])) = 0 := by
  let w := x :: (m ++ [y])
  change (placedList s w).coeff Q = 0
  rw [placedList_eq]
  have hw : w.length = m.length + 2 := by simp [w]
  apply coeff_placed_zero rangeQ s _ (by omega)
  intro short
  let first : Fin w.length := ⟨0, by omega⟩
  let last : Fin w.length := ⟨m.length + 1, by omega⟩
  have hf : w.get first = x := rfl
  have hl : w.get last = y := by simp [w, last, List.get_eq_getElem]
  have := short first last (hf ▸ hx) (hl ▸ hy)
  change m.length + 1 < 0 + k at this
  omega

private theorem left_factor (p : Pauli) (b : Fin 3) (F : Pauli → ℂ) :
    (p.phase (axis b) - (axis b).phase p) * F (p.combine (axis b)) =
    (2 * Complex.I) * ∑ t : Fin 3, crossTable p b t * F (axis t) := by
  cases p <;> fin_cases b <;>
    simp [Pauli.phase, Pauli.combine, crossTable, axis, Fin.sum_univ_three, two_mul] <;> ring_nf

private theorem right_factor (q : Pauli) (a : Fin 3) (F : Pauli → ℂ) :
    (q.phase (axis a) - (axis a).phase q) * F (q.combine (axis a)) =
    -(2 * Complex.I) * ∑ t : Fin 3, F (axis t) * crossTable q t a := by
  cases q <;> fin_cases a <;>
    simp [Pauli.phase, Pauli.combine, crossTable, axis, Fin.sum_univ_three, two_mul] <;> ring_nf <;> simp

private theorem axis_inj : Function.Injective axis := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [axis]

/-- At the left boundary a bond must erase the outer letter. The adjoining
letter gives one row of the Pauli commutator table. -/
theorem left_extension {N k} {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N k) (s : Fin N)
    (i j a b : Fin 3) (p : Pauli) (tail : List Pauli)
    (len : k = tail.length + 2) (room : 2 * (k + 1) ≤ N) :
    (placedList s (axis i :: p :: (tail ++ [axis j]))).response (placed s ![axis a, axis b]) Q =
      if i = a then (2 * Complex.I) * ∑ t : Fin 3, crossTable p b t *
        endpointTable Q (offset s 1) tail t j else 0 := by
  rw [left_list_response (by omega)]
  split
  · rename_i h; subst a
    have same := (Pauli.combine_eq_I (axis i) (axis i)).mpr rfl
    have diag : (axis i).phase (axis i) = 1 := by fin_cases i <;> rfl
    rw [same, listCoeff_cons_I _ _ _ (by simp; omega)]
    simpa [bondFactor, diag, endpointTable] using
      left_factor p b (fun x => listCoeff Q (offset s 1) (x :: (tail ++ [axis j])))
  · rename_i ne
    have nontriv : (axis i).combine (axis a) ≠ .I :=
      fun h => ne (axis_inj ((Pauli.combine_eq_I _ _).mp h))
    have z := listCoeff_zero_long rangeQ s ((axis i).combine (axis a)) (axis j)
      (p.combine (axis b) :: tail) nontriv (XYZZeroField.axis_ne_I _) (by simp; omega)
      (by simp; omega)
    simp only [List.cons_append] at z
    rw [z, mul_zero]

/-- The right boundary supplies the opposite sign in the extension equation. -/
theorem right_extension {N k} {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N k) (s : Fin N)
    (i j a b : Fin 3) (q : Pauli) (pre : List Pauli)
    (len : k = pre.length + 2) (room : 2 * (k + 1) ≤ N) :
    (placedList s ((axis i :: pre) ++ [q, axis j])).response
        (placed (offset s (pre.length + 1)) ![axis a, axis b]) Q =
      if j = b then -(2 * Complex.I) * ∑ t : Fin 3, endpointTable Q s pre i t *
        crossTable q t a else 0 := by
  have resp := right_list_response Q s q (axis j) (axis a) (axis b) (axis i :: pre)
    (by simp; omega)
  simp only [List.length_cons] at resp
  rw [resp]
  split
  · rename_i h; subst b
    have same := (Pauli.combine_eq_I (axis j) (axis j)).mpr rfl
    have diag : (axis j).phase (axis j) = 1 := by fin_cases j <;> rfl
    rw [same, show (axis i :: pre) ++ [q.combine (axis a), Pauli.I] =
        ((axis i :: pre) ++ [q.combine (axis a)]) ++ [.I] by simp, listCoeff_snoc_I]
    simpa [bondFactor, diag, endpointTable] using
      right_factor q a (fun x => listCoeff Q s (axis i :: (pre ++ [x])))
  · rename_i ne
    have nontriv : (axis j).combine (axis b) ≠ .I :=
      fun h => ne (axis_inj ((Pauli.combine_eq_I _ _).mp h))
    have z := listCoeff_zero_long rangeQ s (axis i) ((axis j).combine (axis b))
      (pre ++ [q.combine (axis a)]) (XYZZeroField.axis_ne_I _) nontriv (by simp; omega)
      (by simp; omega)
    simpa [List.append_assoc] using congrArg (bondFactor q (axis j) (axis a) (axis b) * ·) z

/-- If the commutator stays within the candidate's range, its highest extension
coefficients satisfy the same matrix equation as a conserved operator. -/
theorem extension_rows_of_bounded_commutator {N n} (hN : 2 * (n + 4) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3))
    (hc : ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3))
    (s : Fin N) (x y : Pauli) (m : List Pauli) (hm : m.length = n) :
    p.J.map Complex.ofReal * crossTable x * endpointTable Q (offset s 1) (m ++ [y]) =
      endpointTable Q s (x :: m) * crossTable y * p.J.map Complex.ofReal := by
  ext i j
  let w := axis i :: x :: (m ++ [y, axis j])
  have lengthW : w.length = n + 4 := by simp [w, hm]
  let v : PauliWord (n + 4) := fun d => w[d.val]'(by rw [lengthW]; exact d.isLt)
  have vw : placed s v = placedList s w := by
    rw [placedList_eq]
    funext l
    simp only [placed, v, List.get_eq_getElem]
    split <;> rename_i h
    · rw [dite_eq_left (by omega : (l - s).val < w.length)]
    · rw [dite_eq_right (by omega : ¬ (l - s).val < w.length)]
  have first : v 0 ≠ .I := XYZZeroField.axis_ne_I i
  have last : v (Fin.last (n + 3)) ≠ .I := by
    simpa [v, w, ← hm] using XYZZeroField.axis_ne_I j
  have far : ¬ OpenWithin v (n + 3) := by
    intro near
    have := near 0 (Fin.last (n + 3)) first last
    simp at this
  have raw := (extension_end_coefficient (n := n + 1) hN p hQ s v first last).symm.trans
    (coeff_placed_zero hc s v (by omega) far)
  rw [vw] at raw
  have left (a b : Fin 3) := left_extension hQ s i j a b x (m ++ [y])
    (by simp [hm]) hN
  have right (a b : Fin 3) := right_extension hQ s i j a b y (x :: m)
    (by simp [hm]) hN
  simp only [List.append_assoc, List.cons_append, List.nil_append] at left right
  simp only [List.length_cons, hm] at right
  change (∑ a, ∑ b, (p.J a b : ℂ) * ((placedList s w).response (placed s ![axis a, axis b]) Q +
    (placedList s w).response (placed (offset s (n + 2)) ![axis a, axis b]) Q)) = 0 at raw
  have equations (a b : Fin 3) :
      (placedList s w).response (placed s ![axis a, axis b]) Q +
      (placedList s w).response (placed (offset s (n + 2)) ![axis a, axis b]) Q =
      (if i = a then 2 * Complex.I * ∑ t : Fin 3, crossTable x b t *
        endpointTable Q (offset s 1) (m ++ [y]) t j else 0) +
      (if j = b then -(2 * Complex.I) * ∑ t : Fin 3, endpointTable Q s (x :: m) i t *
        crossTable y t a else 0) := by
    exact congrArg₂ (· + ·) (left a b) (right a b)
  simp_rw [equations, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at raw
  have filterRow (a : Fin 3) (f : Fin 3 → ℂ) :
      (∑ b, if i = a then f b else 0) = if i = a then ∑ b, f b else 0 := by
    by_cases h : i = a <;> simp [h]
  simp only [filterRow, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at raw
  have nonzero : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply mul_left_cancel₀ nonzero
  simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three] at raw ⊢
  linear_combination raw

/-- The extension equation holds for the actual endpoint coefficients of
every local conserved operator, including at the closing bond of the ring. -/
theorem physical_extension_rows {N n} (hN : 2 * (n + 4) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (x y : Pauli) (m : List Pauli) (hm : m.length = n) :
    p.J.map Complex.ofReal * crossTable x * endpointTable Q (offset s 1) (m ++ [y]) =
      endpointTable Q s (x :: m) * crossTable y * p.J.map Complex.ofReal := by
  apply extension_rows_of_bounded_commutator hN p hQ.1 _ s x y m hm
  rw [hQ.2.lie_eq]
  exact Submodule.zero_mem _

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
