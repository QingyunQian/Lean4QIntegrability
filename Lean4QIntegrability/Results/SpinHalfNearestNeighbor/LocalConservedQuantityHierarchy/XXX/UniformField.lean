module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Hamiltonian
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

/-! A uniform one-site action moves along the auxiliary line and vanishes on taking the trace. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Matrix Function
open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (site_apply field_eq)

/-- In an open auxiliary product the difference of the two physical actions is a
commutator on the two auxiliary endpoints. -/
private def response (G : Aux) (u : ℂ) (N : ℕ) (s t : Fin N → Spin) : Aux :=
  ∑ j, ((∑ m, G (s j) m • rowMonodromy u N (update s j m) t) -
    ∑ m, G m (t j) • rowMonodromy u N s (update t j m))

private theorem vertex_response (G : Aux) (u : ℂ) (s t : Spin) :
    (∑ m, G s m • vertex u m t) - (∑ m, G m t • vertex u s m) =
      vertex u s t * G - G * vertex u s t := by
  ext a b
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;>
    simp [vertex, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply] <;> ring

private theorem response_succ (G : Aux) (u : ℂ) (N : ℕ) (s t : Fin (N + 1) → Spin) :
    response G u (N + 1) s t =
      ((∑ m, G (s 0) m • vertex u m (t 0)) - ∑ m, G m (t 0) • vertex u (s 0) m) *
        rowMonodromy u N (Fin.tail s) (Fin.tail t) +
      vertex u (s 0) (t 0) * response G u N (Fin.tail s) (Fin.tail t) := by
  rw [response, Fin.sum_univ_succ]
  simp only [rowMonodromy, update_self, Fin.tail_update_zero, Fin.tail_update_succ,
    update_of_ne (Ne.symm (Fin.succ_ne_zero _)), response, mul_sub, sub_mul, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Fin.tail]

private theorem response_eq (G : Aux) (u : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    response G u N s t = rowMonodromy u N s t * G - G * rowMonodromy u N s t := by
  induction N with
  | zero => simp [response, rowMonodromy]
  | succ N ih =>
    rw [response_succ, vertex_response, ih, rowMonodromy]
    noncomm_ring

private theorem site_kernel {N : ℕ} (G : Aux) (i : Fin N) (s v : Fin N → Spin) :
    Op.site G i s v = ∑ m : Spin, if update s i m = v then G (s i) m else 0 := by
  rw [site_apply]
  by_cases off : ∀ j, j ≠ i → s j = v j
  · have eq : ∀ m : Spin, update s i m = v ↔ m = v i := by
      intro m
      refine ⟨fun h => by simpa using congrFun h i, ?_⟩
      rintro rfl
      funext j
      by_cases ji : j = i
      · subst j; simp
      · simpa [ji] using off j ji
    have prod : (∏ j ∈ Finset.univ.erase i, (1 : Aux) (s j) (v j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [off j (Finset.ne_of_mem_erase hj)]
      exact Matrix.one_apply_eq _
    simp [eq, prod]
  · obtain ⟨k, ki, neq⟩ : ∃ k, k ≠ i ∧ s k ≠ v k := by simpa using off
    have bad : ∀ m : Spin, update s i m ≠ v := by
      intro m h
      exact neq (by simpa [ki] using congrFun h k)
    have prod : (∏ j ∈ Finset.univ.erase i, (1 : Aux) (s j) (v j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ki, Finset.mem_univ _⟩) (by simp [neq])
    simp [bad, prod]

private theorem site_transpose {N : ℕ} (G : Aux) (j : Fin N) (s t : Fin N → Spin) :
    Op.site G j s t = Op.site G.transpose j t s := by
  simp only [site_apply, Matrix.transpose_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [Matrix.one_apply, eq_comm]

private theorem site_mul_transfer {N : ℕ} (G : Aux) (u : ℂ) (j : Fin N) (s t : Fin N → Spin) :
    (Op.site G j * transfer N u) s t = ∑ m, G (s j) m * transfer N u (update s j m) t := by
  simp only [Matrix.mul_apply, site_kernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem transfer_mul_site {N : ℕ} (G : Aux) (u : ℂ) (j : Fin N) (s t : Fin N → Spin) :
    (transfer N u * Op.site G j) s t = ∑ m, G m (t j) * transfer N u s (update t j m) := by
  simp only [Matrix.mul_apply, site_transpose G j _ t, site_kernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite, mul_comm]

/-- Every spatially uniform one-site field commutes with the periodic transfer matrix.
Neither Hermiticity nor an alignment assumption on the on-site matrix is needed. -/
theorem uniform_field_commute (G : Aux) (N : ℕ) (u : ℂ) :
    Commute (∑ j : Fin N, Op.site G j) (transfer N u) := by
  unfold Commute SemiconjBy
  ext s t
  have tr := congrArg Matrix.trace (response_eq G u N s t)
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] at tr
  simp only [response, Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Finset.sum_sub_distrib] at tr
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply, site_mul_transfer, transfer_mul_site]
  simpa only [transfer] using sub_eq_zero.mp tr

/-- Differentiating transfer commutation and cancelling the regular translation gives
commutation with the exchange sum. -/
theorem nearestSwapSum_commute {N : ℕ} (hN : 2 ≤ N) (u : ℂ) :
    Commute (nearestSwapSum N) (transfer N u) := by
  open scoped Matrix.Norms.Operator in
  have d : Commute (nearestSwapSum N * transfer N 0) (transfer N u) := by
    have d₀ := transfer_hasDerivAt_zero N hN
    have left := d₀.mul_const (transfer N u)
    have right := d₀.const_mul (transfer N u)
    rw [show (fun v => transfer N v * transfer N u) = (fun v => transfer N u * transfer N v) from
      funext fun v => (transfer_commute N v u).eq] at left
    exact left.unique right
  have inv : transfer N 0 * (transfer N 0)⁻¹ = 1 := by
    rw [transfer_zero_inv N (by omega), transfer_zero N (by omega), ← sitePermutation_mul]
    change sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
    rw [inv_mul_cancel]
    exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)
  have e : nearestSwapSum N * transfer N u * transfer N 0 =
      transfer N u * nearestSwapSum N * transfer N 0 := by
    rw [Matrix.mul_assoc, (transfer_commute N u 0).eq, ← Matrix.mul_assoc, d.eq, Matrix.mul_assoc]
  unfold Commute SemiconjBy
  simpa only [Matrix.mul_assoc, inv, mul_one] using congrArg (· * (transfer N 0)⁻¹) e

/-- On the registered XXX subdomain, every transfer commutes with the periodic
Hamiltonian for all three real components of the uniform magnetic field. -/
theorem xxx_hamiltonian_commute {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (hp : xxx p) (u : ℂ) :
    Commute (hamiltonian .periodic p N) (transfer N u) := by
  obtain ⟨J, _, hJ⟩ := (full_rank_scalar_iff p).mp hp
  let q : Parameters := ⟨p.J, 0⟩
  have split : hamiltonian .periodic p N = hamiltonian .periodic q N +
      ∑ j : Fin N, Op.site (NoHigherLocalCharges.IsingMixed.spin p.b) j := by
    rw [← field_eq]
    simp [q, hamiltonian, bondDensity]
  rw [split, hamiltonian_eq_logarithmic_derivative hN q J hJ rfl, logarithmic_derivative_zero N hN]
  apply Commute.add_left _ (uniform_field_commute _ N u)
  exact (((nearestSwapSum_commute hN u).smul_left (2 : ℕ)).sub_left
    ((Commute.one_left _).smul_left N)).smul_left (J : ℂ)


end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
