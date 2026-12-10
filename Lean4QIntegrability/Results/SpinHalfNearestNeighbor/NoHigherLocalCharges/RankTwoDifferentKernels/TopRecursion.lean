module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.FactorSlices
import Lean4QIntegrability.Knowledge.Pauli.Window

/-! Recursion for the top Pauli coefficients at arbitrary finite range. A shared
factor for two successive windows satisfies the leading equation at the next
shorter range. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor
open PlanarInPlane (crossTable)
open XYZZeroField (couplings triple cross)
open Chain (offset)

/-- The exchange matrices, in order, separated by the cross matrices of the
interior Pauli letters. There is one exchange matrix when there are no letters. -/
noncomputable def orderedTopProduct (A : Matrix (Fin 3) (Fin 3) ℂ) :
    List Pauli → Matrix (Fin 3) (Fin 3) ℂ
  | [] => A
  | x :: m => A * crossTable x * orderedTopProduct A m

/-- Leading equation for tables with a fixed number of interior letters.
The two-site base case has no interior, and each higher equation uses the common
middle of a pair of overlapping windows. -/
def TopSliceEquation {N : ℕ} (A : Matrix (Fin 3) (Fin 3) ℂ)
    (T : Fin N → List Pauli → Matrix (Fin 3) (Fin 3) ℂ) : ℕ → Prop
  | 0 => ∀ s x, T s [] * crossTable x * A = A * crossTable x * T (offset s 1) []
  | n+1 => ∀ s m, m.length = n → ∀ x y,
      T s (x :: m) * crossTable y * A = A * crossTable x * T (offset s 1) (m ++ [y])

private theorem cross_table_triple (A B : Matrix (Fin 3) (Fin 3) ℂ) (i e j : Fin 3) :
    (A * crossTable (axis e) * B) i j = triple A B i e j := by
  fin_cases e <;> simp [crossTable, axis, triple, cross, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- At each length a single scalar works at every starting site and for every
sequence of interior letters, including those containing identity letters. -/
theorem eq_smul_orderedTopProduct {N : ℕ} (size : 8 ≤ N) {p : Parameters}
    (hp : rankTwoDifferentKernels p ∨ p.J.det ≠ 0) (n : ℕ)
    (T : Fin N → List Pauli → Matrix (Fin 3) (Fin 3) ℂ) (eq : TopSliceEquation (couplings p) T n) :
    ∃ c : ℂ, ∀ s m, m.length = n → T s m = c • orderedTopProduct (couplings p) m := by
  classical
  have : NeZero N := ⟨by omega⟩
  let A := couplings p
  have rank : 2 ≤ p.J.rank := by
    rcases hp with two | det
    · exact two.1.ge
    · rw [rank_three_iff_det_ne_zero.mpr det]
      decide
  induction n generalizing T with
  | zero =>
    have shared (s : Fin N) : ∃ c : ℂ, T s [] = c • A ∧ T (offset s 1) [] = c • A := by
      apply eq_smul_pair_of_rankTwo_or_det hp
      intro i e j
      rw [← cross_table_triple, ← cross_table_triple]
      exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) (eq s (axis e))
    have step (s : Fin N) : T (offset s 1) [] = T s [] := by
      obtain ⟨_, left, right⟩ := shared s
      exact right.trans left.symm
    have travel (j : ℕ) : T (offset 0 j) [] = T 0 [] := by
      induction j with
      | zero => simp
      | succ j ih => rw [← offset_add, step, ih]
    obtain ⟨c, hc, _⟩ := shared 0
    refine ⟨c, fun s m len => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp len
    have start : offset 0 s.val = s := Fin.ext (by simp [Nat.mod_eq_of_lt s.isLt])
    exact (start ▸ travel s.val).trans hc
  | succ n ih =>
    have factors (s : Fin N) (m : List Pauli) :
        ∃ D : Matrix (Fin 3) (Fin 3) ℂ, m.length = n →
          (∀ x, T s (x :: m) = A * crossTable x * D) ∧
          ∀ y, T (offset s 1) (m ++ [y]) = D * crossTable y * A := by
      by_cases len : m.length = n
      · obtain ⟨D, first, last⟩ := factor_slices_of_rank rank
          (fun x => T s (x :: m)) (fun y => T (offset s 1) (m ++ [y])) (eq s m len)
        exact ⟨D, fun _ => ⟨first, last⟩⟩
      · exact ⟨0, fun h => (len h).elim⟩
    choose D factor using factors
    have lower : TopSliceEquation A D n := by
      cases n with
      | zero =>
        intro s x
        exact ((factor s [] rfl).2 x).symm.trans ((factor (offset s 1) [] rfl).1 x)
      | succ k =>
        intro s m len x y
        have left := (factor s (x :: m) (by simp [len])).2 y
        have right := (factor (offset s 1) (m ++ [y]) (by simp [len])).1 x
        exact left.symm.trans right
    obtain ⟨c, hc⟩ := ih D lower
    refine ⟨c, fun s m len => ?_⟩
    cases m with
    | nil => simp at len
    | cons x m =>
      have shorter : m.length = n := by simpa using len
      rw [(factor s m shorter).1 x, hc s m shorter, Matrix.mul_smul]
      rfl

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
