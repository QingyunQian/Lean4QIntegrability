module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Rational
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

/-! Auxiliary-space transfer matrices for the rational spin-1/2 chain.
Each auxiliary matrix entry fixes the outgoing and incoming physical spins.
Tracing the ordered product closes the auxiliary line around the ring. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open scoped Kronecker
open Matrix

noncomputable section

abbrev Spin := Fin 2
abbrev Aux := Matrix Spin Spin ℂ
private abbrev AuxPair := Matrix (Spin × Spin) (Spin × Spin) ℂ

/-- Fix the physical indices of the rational vertex `u I + P`. -/
def vertex (u : ℂ) (s t : Spin) : Aux := fun a b =>
  (if a = b ∧ s = t then u else 0) + (if a = t ∧ s = b then 1 else 0)

/-- The vertex entries agree with the two-site rational R-matrix in auxiliary–physical order. -/
theorem vertex_eq_rMatrix (u : ℂ) (s t a b : Spin) :
    vertex u s t a b = rMatrix (0 : Fin 2) 1 u ![a, s] ![b, t] := by
  simp [vertex, rMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, swap_apply,
    funext_iff, Fin.forall_fin_succ, Function.comp_def, Equiv.swap_apply_def, and_comm,
    mul_ite]

/-- Auxiliary-space monodromy after fixing the physical row and column. -/
def rowMonodromy (u : ℂ) : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → Aux
  | 0, _, _ => 1
  | N + 1, s, t => vertex u (s 0) (t 0) * rowMonodromy u N (Fin.tail s) (Fin.tail t)

/-- The periodic transfer operator at spectral parameter `u`. -/
def transfer (N : ℕ) (u : ℂ) : Op Spin (Fin N) := fun s t => Matrix.trace (rowMonodromy u N s t)

private def doubleVertex (u v : ℂ) (s t : Spin) : AuxPair :=
  ∑ m, (vertex u s m) ⊗ₖ (vertex v m t)

private def doubleRow (u v : ℂ) (N : ℕ) (s t : Fin N → Spin) : AuxPair :=
  ∑ m, (rowMonodromy u N s m) ⊗ₖ (rowMonodromy v N m t)

private theorem doubleRow_succ (u v : ℂ) (N : ℕ) (s t : Fin (N + 1) → Spin) :
    doubleRow u v (N + 1) s t =
      doubleVertex u v (s 0) (t 0) * doubleRow u v N (Fin.tail s) (Fin.tail t) := by
  classical
  unfold doubleRow doubleVertex
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, rowMonodromy, Fin.cons_zero,
    Fin.tail_cons, Matrix.mul_kronecker_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem trace_doubleRow (u v : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    (doubleRow u v N s t).trace = (transfer N u * transfer N v) s t := by
  simp only [doubleRow, Matrix.trace_sum, Matrix.trace_kronecker, Matrix.mul_apply, transfer]

-- The permutation of the two auxiliary indices turns the rational R into the
-- checked R-matrix. Both sides then use the same order of the auxiliary factors.
private def braid (d : ℂ) : AuxPair := fun a b =>
  (if a = b then 1 else 0) + (if a = (b.2, b.1) then d else 0)

private theorem local_exchange (u v : ℂ) (s t : Spin) :
    braid (u - v) * doubleVertex u v s t = doubleVertex v u s t * braid (u - v) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [braid, doubleVertex, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, vertex] <;> ring

private theorem row_exchange (u v : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    braid (u - v) * doubleRow u v N s t = doubleRow v u N s t * braid (u - v) := by
  induction N with
  | zero => simp [doubleRow, rowMonodromy]
  | succ N ih =>
    rw [doubleRow_succ, doubleRow_succ, ← Matrix.mul_assoc, local_exchange,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private theorem braid_inverse_product (d : ℂ) :
    braid d * braid (-d) = (1 - d ^ 2) • (1 : AuxPair) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [braid, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem commute_regular (N : ℕ) (u v : ℂ) (regular : 1 - (u - v) ^ 2 ≠ 0) :
    Commute (transfer N u) (transfer N v) := by
  ext s t
  let d := u - v
  have inv := braid_inverse_product d
  have inv' : braid (-d) * braid d = (1 - d ^ 2) • (1 : AuxPair) := by
    simpa using braid_inverse_product (-d)
  have ex := congrArg (fun M : AuxPair => Matrix.trace (M * braid (-d))) (row_exchange u v N s t)
  change Matrix.trace (braid d * doubleRow u v N s t * braid (-d)) =
    Matrix.trace (doubleRow v u N s t * braid d * braid (-d)) at ex
  rw [Matrix.trace_mul_cycle, inv', Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc (doubleRow v u N s t), inv, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul, trace_doubleRow, trace_doubleRow] at ex
  exact mul_left_cancel₀ regular ex

private theorem continuous_monodromy (N : ℕ) (s t : Fin N → Spin) :
    Continuous (fun u => rowMonodromy u N s t) := by
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    apply Continuous.matrix_mul _ (ih _ _)
    apply continuous_matrix
    intro i j
    simp only [vertex]
    split <;> split <;> fun_prop

/-- Rational transfer matrices on a finite periodic spin chain commute at all complex
spectral parameters, including the two differences where the local R is singular. -/
theorem transfer_commute (N : ℕ) (u v : ℂ) : Commute (transfer N u) (transfer N v) := by
  classical
  have cont : Continuous (transfer N) :=
    continuous_matrix fun s t => (continuous_monodromy N s t).matrix_trace
  have dense := (dense_univ : Dense (Set.univ : Set ℂ)).sdiff_finset {v + 1, v - 1}
  have eq : Set.EqOn (fun x => transfer N x * transfer N v) (fun x => transfer N v * transfer N x)
      (Set.univ \ (↑({v + 1, v - 1} : Finset ℂ) : Set ℂ)) := by
    intro x hx
    apply commute_regular
    intro zero
    have prod : (x-v - 1) * (x-v + 1) = 0 := by linear_combination -zero
    apply hx.2
    rcases mul_eq_zero.mp prod with h | h
    · exact Finset.mem_insert.mpr (Or.inl (by linear_combination h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linear_combination h)))
  exact eq.closure (cont.mul continuous_const) (continuous_const.mul cont) (dense u)

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
