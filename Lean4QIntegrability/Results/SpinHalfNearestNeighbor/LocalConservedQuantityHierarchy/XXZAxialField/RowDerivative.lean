module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.TransferField
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.MarkedBond
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Matrix.Normed

/-! The derivative of the transfer at one is the sum of regular rows with precisely
one differentiated vertex. The other vertices each contribute a factor of q² − 1. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux)
open scoped Matrix.Norms.Elementwise

/-- Ordered product of auxiliary matrices with the factor at `i` replaced by `v i`. -/
noncomputable def insertion {N : ℕ} (f v : Fin N → Aux) (i : Fin N) : Aux :=
  (List.ofFn fun j => if i = j then v j else f j).prod

private theorem insertion_zero {N : ℕ} (f v : Fin (N + 1) → Aux) :
    insertion f v 0 = v 0 * (List.ofFn (Fin.tail f)).prod := by
  simp [insertion, List.ofFn_succ, Ne.symm (Fin.succ_ne_zero _)]
  rfl

private theorem insertion_succ {N : ℕ} (f v : Fin (N + 1) → Aux) (i : Fin N) :
    insertion f v i.succ = f 0 * insertion (Fin.tail f) (Fin.tail v) i := by
  simp [insertion, List.ofFn_succ, Fin.tail]

private theorem matrix_product_derivative {f g : ℂ → Aux} {F G : Aux} {x : ℂ}
    (hf : HasDerivAt f F x) (hg : HasDerivAt g G x) :
    HasDerivAt (fun z => f z * g z) (F * g x + f x * G) x := by
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf a) i).fun_mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) b)

/-- The derivative of an ordered row is the sum over its single differentiated factors. -/
theorem ordered_derivative {N : ℕ} (f : Fin N → ℂ → Aux) (v : Fin N → Aux)
    (x : ℂ) (d : ∀ i, HasDerivAt (f i) (v i) x) :
    HasDerivAt (fun z => (List.ofFn fun i => f i z).prod)
      (∑ i, insertion (fun j => f j x) v i) x := by
  induction N with
  | zero =>
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    simpa using hasDerivAt_const x ((1 : Aux) a b)
  | succ N ih =>
    have tail := ih (fun i : Fin N => f i.succ) (Fin.tail v) (fun i => d i.succ)
    have tails : Fin.tail (fun j => f j x) = (fun j => f j.succ x) := rfl
    simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, insertion_zero, insertion_succ,
      tails]
    simpa only [Finset.mul_sum] using matrix_product_derivative (d 0) tail

private theorem scale_product {N : ℕ} (c : ℂ) (f : Fin N → Aux) :
    (List.ofFn fun j => c • f j).prod = c ^ N • (List.ofFn f).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ' c N]

private theorem scale_insertion {N : ℕ} (c : ℂ) (f v : Fin N → Aux) (i : Fin N) :
    insertion (fun j => c • f j) v i = c ^ (N - 1) • insertion f v i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [insertion_zero, Nat.add_sub_cancel]
      rw [show Fin.tail (fun i => c • f i) = (fun j => c • Fin.tail f j) from rfl, scale_product, Matrix.mul_smul]
    · have hN := j.isLt
      simp only [insertion_succ, Nat.add_sub_cancel]
      rw [show Fin.tail (fun i => c • f i) = (fun j => c • Fin.tail f j) from rfl, ih,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]

/-- The physical two-spin derivative with its outgoing and incoming physical spins fixed. -/
noncomputable def vertexDerivative (q : ℂ) (s t : Spin) : Aux :=
  fun a b => regularDerivative (0 : Fin 2) 1 q ![a,s] ![b,t]

private theorem vertex_derivative (q : ℂ) (s t : Spin) :
    HasDerivAt (fun z => vertex q z s t)
      (vertexDerivative q s t) 1 := by
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  simp_rw [vertex_eq_rMatrix]
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_regular (0 : Fin 2) 1 q) ![a,s]) ![b,t]

private theorem row_eq_product (q z : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    rowMonodromy q z N s t = (List.ofFn fun i => vertex q z (s i) (t i)).prod := by
  induction N with
  | zero => simp [rowMonodromy]
  | succ N ih => rw [rowMonodromy, List.ofFn_succ, List.prod_cons, ih]; rfl

/-- At the regular point the finite transfer derivative is the auxiliary trace of
each possible single insertion of the two-spin R derivative. This includes q=±1. -/
theorem transfer_hasDerivAt_marked (q : ℂ) (N : ℕ) :
    HasDerivAt (transfer q N) ((q ^ 2 - 1) ^ (N - 1) •
      (∑ i : Fin N, markedTrace i (regularDerivative (0 : Fin 2) 1 q))) 1 := by
  apply hasDerivAt_pi.mpr
  intro s
  apply hasDerivAt_pi.mpr
  intro t
  let f (i : Fin N) (z : ℂ) : Aux := vertex q z (s i) (t i)
  let v (i : Fin N) : Aux := vertexDerivative q (s i) (t i)
  have d := ordered_derivative f v 1 (fun i => vertex_derivative q (s i) (t i))
  have tr := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hasDerivAt_pi.mp (hasDerivAt_pi.mp d a) a
  have reg (j : Fin N) : f j 1 = (q ^ 2 - 1) • XXX.vertex 0 (s j) (t j) :=
    vertex_one q (s j) (t j)
  simp_rw [reg, scale_insertion] at tr
  convert tr using 1
  · funext z
    simp [transfer, row_eq_product, f, Matrix.trace]
  · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, markedTrace, Matrix.trace,
      Matrix.diag_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
