module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.TopRecursion
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.CommutatorRange
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.MarkedWindow
import Lean4QIntegrability.Knowledge.Pauli.RangeReduction

/-! The two boundary bonds act on the two overlapping highest-range tables.
For an ordered exchange product their contributions cancel at every start. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor PlanarInPlane XYZZeroField
open Chain (offset)

private theorem orderedTopProduct_snoc (A : Matrix (Fin 3) (Fin 3) ℂ)
    (pre : List Pauli) (y : Pauli) :
    orderedTopProduct A (pre ++ [y]) = orderedTopProduct A pre * crossTable y * A := by
  induction pre with
  | nil => rfl
  | cons x pre ih => simp only [List.cons_append, orderedTopProduct, ih, Matrix.mul_assoc]

private theorem label_of_ne_I {x : Pauli} (h : x ≠ .I) : ∃ a : Fin 3, x = axis a := by
  cases x with
  | I => exact (h rfl).elim
  | X => exact ⟨0, rfl⟩
  | Y => exact ⟨1, rfl⟩
  | Z => exact ⟨2, rfl⟩

private theorem placed_ofFn {N k} (s : Fin N) (v : PauliWord k) :
    placed s v = placedList s (List.ofFn v) := by
  have same : readList (List.ofFn v) (by simp : (List.ofFn v).length = k) = v := by
    funext d; simp [readList]
  rw [← placed_readList s (List.ofFn v) (by simp : (List.ofFn v).length = k), same]

/-- An extended word has one contribution from each boundary bond. Their
difference is the indicated entry of the two overlapping endpoint tables. -/
private theorem extended_row {N n} (size : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2))
    (s : Fin N) (v : PauliWord (n + 3)) (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 2)) ≠ .I)
    (i j : Fin 3) (x y : Pauli) (pre tail : List Pauli) (hp : pre.length = n)
    (ht : tail.length = n)
    (leftW : placed s v = placedList s (axis i :: x :: (tail ++ [axis j])))
    (rightW : placed s v = placedList s ((axis i :: pre) ++ [y, axis j])) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ =
      2 * Complex.I * ((couplings p * crossTable x * endpointTable Q (offset s 1) tail) i j -
        (endpointTable Q s pre * crossTable y * couplings p) i j) := by
  rw [extension_end_coefficient size p hQ s v hl hr]
  have left (a b : Fin 3) := left_extension hQ s i j a b x tail (by omega) size
  have right (a b : Fin 3) := right_extension hQ s i j a b y pre (by omega) size
  simp only [← leftW] at left
  simp only [← rightW, hp] at right
  simp_rw [left, right, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  have filterRow (a : Fin 3) (f : Fin 3 → ℂ) :
      (∑ b, if i = a then f b else 0) = if i = a then ∑ b, f b else 0 := by
    by_cases h : i = a <;> simp [h]
  simp only [filterRow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [couplings, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three]
  ring

/-- A common ordered product in the highest-range rows suffices for the
commutator to stay within the candidate's range, for any exchange and field. -/
public theorem physical_top_converse {N n : ℕ} (size : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2))
    (c : ℂ) (tables : ∀ s m, m.length = n →
      endpointTable Q s m = c • orderedTopProduct (couplings p) m) :
    ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) := by
  have two : 2 ≤ N := by omega
  have hamiltonian_eq : Chain.translationSum .periodic two (hokkyoDensity p) =
      hamiltonian .periodic p N := (hokkyoDensity_isBondDensity p).2 N two two
  apply reduce_of_top_zero (by omega)
  · rw [← hamiltonian_eq]
    exact Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.bond_sum_lie_mem two _ rangeQ
  intro s v hl hr
  obtain ⟨i, first⟩ := label_of_ne_I hl
  obtain ⟨j, last⟩ := label_of_ne_I hr
  let mid (d : Fin (n + 1)) := v d.succ.castSucc
  let pre := List.ofFn fun d : Fin n => mid d.castSucc
  let tail := List.ofFn fun d : Fin n => mid d.succ
  let x := mid 0
  let y := mid (Fin.last n)
  have hp : pre.length = n := List.length_ofFn
  have ht : tail.length = n := List.length_ofFn
  have consMid : List.ofFn mid = x :: tail := List.ofFn_succ
  have snocMid : List.ofFn mid = pre ++ [y] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  have letters : List.ofFn v = axis i :: (List.ofFn mid ++ [axis j]) := by
    rw [← first, ← last, List.ofFn_succ', List.ofFn_succ, List.concat_eq_append]
    rfl
  have word := placed_ofFn s v
  rw [letters] at word
  have leftW := word
  rw [consMid, List.cons_append] at leftW
  have rightW := word
  rw [snocMid, List.append_assoc] at rightW
  rw [extended_row size p rangeQ s v hl hr i j x y pre tail hp ht leftW rightW,
    tables _ _ ht, tables _ _ hp, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  have overlap : couplings p * crossTable x * orderedTopProduct (couplings p) tail =
      orderedTopProduct (couplings p) pre * crossTable y * couplings p := by
    change orderedTopProduct (couplings p) (x :: tail) = _
    rw [← consMid, snocMid, orderedTopProduct_snoc]
  rw [overlap, sub_self, mul_zero]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
