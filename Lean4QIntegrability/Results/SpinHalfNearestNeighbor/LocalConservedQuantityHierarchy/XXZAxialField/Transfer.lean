module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.SixVertex
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Transfer
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

/-! The periodic six-vertex transfer matrix is the auxiliary trace of the ordered
product of local R-matrices. A homogeneous checked R-matrix intertwines the two
rows without division, including at a zero spectral parameter. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open scoped Kronecker
open XXX (Spin Aux)
open Matrix

noncomputable section

/-- Auxiliary matrix of the six-vertex weights with outgoing and incoming spins fixed. -/
def vertex (q z : ℂ) (s t : Spin) : Aux := fun a b =>
  (if a = b ∧ s = t then if a = s then q ^ 2 * z ^ 2 - 1 else q * (z ^ 2 - 1) else 0) +
    (if a = t ∧ b = s ∧ a ≠ s then (q ^ 2 - 1) * z else 0)

/-- The auxiliary vertex uses the same normalization as the physical two-site R-matrix. -/
theorem vertex_eq_rMatrix (q z : ℂ) (s t a b : Spin) :
    vertex q z s t a b = rMatrix (0 : Fin 2) 1 q z ![a, s] ![b, t] := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;>
    simp [vertex, rMatrix, parallelSpins, Matrix.add_apply,
      Matrix.smul_apply, XXX.swap_apply, funext_iff, Fin.forall_fin_succ,
      Function.comp_def, Equiv.swap_apply_def] <;> ring

/-- Multiply the vertices in order of increasing physical site. -/
def rowMonodromy (q z : ℂ) : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → Aux
  | 0, _, _ => 1
  | N + 1, s, t => vertex q z (s 0) (t 0) * rowMonodromy q z N (Fin.tail s) (Fin.tail t)

/-- The transfer matrix of the finite periodic chain, closed by the auxiliary trace. -/
def transfer (q : ℂ) (N : ℕ) (z : ℂ) : Op Spin (Fin N) :=
  fun s t => Matrix.trace (rowMonodromy q z N s t)

abbrev AuxPair := Matrix (Spin × Spin) (Spin × Spin) ℂ

private def doubleVertex (q u v : ℂ) (s t : Spin) : AuxPair :=
  ∑ m, (vertex q u s m) ⊗ₖ (vertex q v m t)

/-- Product of two monodromies summed over the intermediate physical configuration. -/
def doubleRow (q u v : ℂ) (N : ℕ) (s t : Fin N → Spin) : AuxPair :=
  ∑ m, (rowMonodromy q u N s m) ⊗ₖ (rowMonodromy q v N m t)

private theorem doubleRow_succ (q u v : ℂ) (N : ℕ) (s t : Fin (N + 1) → Spin) :
    doubleRow q u v (N + 1) s t =
      doubleVertex q u v (s 0) (t 0) * doubleRow q u v N (Fin.tail s) (Fin.tail t) := by
  classical
  unfold doubleRow doubleVertex
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, rowMonodromy, Fin.cons_zero,
    Fin.tail_cons, Matrix.mul_kronecker_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem trace_doubleRow (q u v : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    (doubleRow q u v N s t).trace = (transfer q N u * transfer q N v) s t := by
  simp only [doubleRow, Matrix.trace_sum, Matrix.trace_kronecker, Matrix.mul_apply, transfer]

/-- Homogeneous checked R-matrix. For nonzero `v` it is `v²` times the
permutation composed with the six-vertex matrix at `u/v`. -/
def braid (q u v : ℂ) : AuxPair := fun a b =>
  (if a = b then if a.1 = a.2 then q ^ 2 * u ^ 2 - v ^ 2 else (q ^ 2 - 1) * u * v else 0) +
    (if a = (b.2, b.1) ∧ a.1 ≠ a.2 then q * (u ^ 2 - v ^ 2) else 0)

private theorem local_exchange (q u v : ℂ) (s t : Spin) :
    braid q u v * doubleVertex q u v s t = doubleVertex q v u s t * braid q u v := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [braid, doubleVertex, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, vertex] <;> ring

/-- Row RTT for every finite chain and every pair of multiplicative spectral parameters. -/
theorem row_exchange (q u v : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    braid q u v * doubleRow q u v N s t = doubleRow q v u N s t * braid q u v := by
  induction N with
  | zero => simp [doubleRow, rowMonodromy]
  | succ N ih =>
    rw [doubleRow_succ, doubleRow_succ, ← Matrix.mul_assoc, local_exchange,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private def inverseScalar (q u v : ℂ) : ℂ :=
  (q ^ 2 * u ^ 2 - v ^ 2) * (q ^ 2 * v ^ 2 - u ^ 2)

private theorem braid_inverse_product (q u v : ℂ) :
    braid q u v * braid q v u = (inverseScalar q u v) • (1 : AuxPair) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [braid, inverseScalar, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem commute_regular (q : ℂ) (N : ℕ) (u v : ℂ) (regular : inverseScalar q u v ≠ 0) :
    Commute (transfer q N u) (transfer q N v) := by
  ext s t
  have inv := braid_inverse_product q u v
  have inv' : braid q v u * braid q u v = (inverseScalar q u v) • (1 : AuxPair) := by
    simpa only [inverseScalar, mul_comm (q ^ 2 * v ^ 2 - u ^ 2)] using braid_inverse_product q v u
  have ex := congrArg (fun M : AuxPair => Matrix.trace (M * braid q v u)) (row_exchange q u v N s t)
  change Matrix.trace (braid q u v * doubleRow q u v N s t * braid q v u) =
    Matrix.trace (doubleRow q v u N s t * braid q u v * braid q v u) at ex
  rw [Matrix.trace_mul_cycle, inv', Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc (doubleRow q v u N s t), inv, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul, trace_doubleRow, trace_doubleRow] at ex
  exact mul_left_cancel₀ regular ex

private theorem continuous_monodromy (q : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    Continuous (fun z => rowMonodromy q z N s t) := by
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    apply Continuous.matrix_mul _ (ih _ _)
    apply continuous_matrix
    intro a b
    simp only [vertex]
    split_ifs <;> fun_prop

private theorem commute_of_right_ne_zero (q : ℂ) (N : ℕ) (u v : ℂ) (hv : v ≠ 0) :
    Commute (transfer q N u) (transfer q N v) := by
  classical
  have cont : Continuous (transfer q N) :=
    continuous_matrix fun s t => (continuous_monodromy q N s t).matrix_trace
  let roots : Finset ℂ := {q * v, -(q * v), v / q, -(v / q)}
  have dense := (dense_univ : Dense (Set.univ : Set ℂ)).sdiff_finset roots
  have eq : Set.EqOn (fun x => transfer q N x * transfer q N v)
      (fun x => transfer q N v * transfer q N x) (Set.univ \ (↑roots : Set ℂ)) := by
    intro x hx
    apply commute_regular
    intro zero
    apply hx.2
    change x ∈ roots
    simp only [roots, Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp zero with h | h
    · have h' : (q*x-v) * (q*x+v) = 0 := by linear_combination h
      have hq : q ≠ 0 := by
        rintro rfl
        simp [hv] at h'
      rcases mul_eq_zero.mp h' with lo | hi
      · exact Or.inr (Or.inr (Or.inl ((eq_div_iff hq).2 (by linear_combination lo))))
      · apply Or.inr ∘ Or.inr ∘ Or.inr
        rw [← neg_div, eq_div_iff hq]
        linear_combination hi
    · have h' : (q*v-x) * (q*v+x) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with lo | hi
      · exact Or.inl (by linear_combination -lo)
      · exact Or.inr (Or.inl (by linear_combination hi))
  exact eq.closure (cont.mul continuous_const) (continuous_const.mul cont) (dense u)

/-- Periodic six-vertex transfer matrices commute at all complex anisotropy and
spectral parameters, including every singular intertwiner and both zero parameters. -/
theorem transfer_commute (q : ℂ) (N : ℕ) (u v : ℂ) :
    Commute (transfer q N u) (transfer q N v) := by
  by_cases hv : v = 0
  · subst v
    by_cases hu : u = 0
    · subst u; exact Commute.refl _
    · exact (commute_of_right_ne_zero q N 0 u hu).symm
  · exact commute_of_right_ne_zero q N u v hv

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
