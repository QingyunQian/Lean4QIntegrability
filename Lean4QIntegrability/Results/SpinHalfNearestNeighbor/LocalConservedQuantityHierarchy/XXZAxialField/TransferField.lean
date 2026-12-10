module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Transfer
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Regularity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction

/-! Regularity fixes the direction of the cyclic translation. The local six-vertex
ice rule transports the eigenvalue of any diagonal field along the auxiliary line;
tracing the line leaves the uniform physical field conserved. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux sitePermutation)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis)

/-- At the regular point the local weights reduce to a scalar multiple of the swap vertex. -/
theorem vertex_one (q : ℂ) (s t : Spin) :
    vertex q 1 s t = (q ^ 2 - 1) • XXX.vertex 0 s t := by
  ext a b
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;>
    simp [vertex, XXX.vertex, Matrix.smul_apply]

private theorem row_one (q : ℂ) (N : ℕ) (s t : Fin N → Spin) :
    rowMonodromy q 1 N s t = (q ^ 2 - 1) ^ N • XXX.rowMonodromy 0 N s t := by
  induction N with
  | zero => simp [rowMonodromy, XXX.rowMonodromy]
  | succ N ih =>
    rw [rowMonodromy, XXX.rowMonodromy, vertex_one, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ' _ N]

/-- The nonempty periodic transfer at its regular point is the backward cyclic shift
times one factor of `q² − 1` for each site. -/
theorem transfer_one (q : ℂ) (N : ℕ) (hN : 0 < N) :
    transfer q N 1 = (q ^ 2 - 1) ^ N • sitePermutation (finRotate N).symm := by
  rw [← XXX.transfer_zero N hN]
  ext s t
  simp only [transfer, row_one, Matrix.trace_smul, Matrix.smul_apply, XXX.transfer]

private theorem vertex_ice (g : Spin → ℂ) (q z : ℂ) (s t a b : Spin)
    (nz : vertex q z s t a b ≠ 0) : g a + g s = g b + g t := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;> simp_all [vertex, add_comm]

private theorem row_ice (g : Spin → ℂ) (q z : ℂ) (N : ℕ) (s t : Fin N → Spin) (a b : Spin)
    (nz : rowMonodromy q z N s t a b ≠ 0) : g a + ∑ i, g (s i) = g b + ∑ i, g (t i) := by
  induction N generalizing a with
  | zero =>
    by_cases h : a = b
    · simp [h]
    · simp [rowMonodromy, h] at nz
  | succ N ih =>
    rw [rowMonodromy, Matrix.mul_apply] at nz
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    rcases mul_ne_zero_iff.mp hm with ⟨head, tail⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => g (t i))]
    have h := ih (Fin.tail s) (Fin.tail t) m tail
    simp only [Fin.tail] at h
    linear_combination vertex_ice g q z (s 0) (t 0) a m head + h

/-- A nonzero matrix element connects configurations with identical total diagonal charge. -/
theorem transfer_ice (g : Spin → ℂ) (q z : ℂ) (N : ℕ) (s t : Fin N → Spin)
    (nz : transfer q N z s t ≠ 0) : ∑ i, g (s i) = ∑ i, g (t i) := by
  change ∑ a, rowMonodromy q z N s t a a ≠ 0 at nz
  obtain ⟨a, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  exact add_left_cancel (row_ice g q z N s t a a hm)

private theorem site_diagonal (g : Spin → ℂ) {N : ℕ} (i : Fin N) :
    Op.site (Matrix.diagonal g) i = Matrix.diagonal (fun s => g (s i)) := by
  ext s t
  rw [NoHigherLocalCharges.IsingMixed.site_apply]
  by_cases eq : s = t
  · subst t
    simp
  · rw [Matrix.diagonal_apply_ne _ eq]
    obtain ⟨j, diff⟩ := Function.ne_iff.mp eq
    by_cases same : j = i
    · subst j
      simp [diff]
    · have h := Finset.prod_eq_zero (s := Finset.univ.erase i)
          (f := fun l => (1 : Aux) (s l) (t l)) (Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩)
          (by simp [diff])
      rw [h, mul_zero]

/-- Every uniform diagonal on-site action commutes with the six-vertex transfer. -/
theorem diagonal_field_commute (g : Spin → ℂ) (q z : ℂ) (N : ℕ) :
    Commute (∑ i : Fin N, Op.site (Matrix.diagonal g) i) (transfer q N z) := by
  have d : (∑ i : Fin N, Op.site (Matrix.diagonal g) i) =
      Matrix.diagonal (fun s => ∑ i, g (s i)) := by
    simp only [site_diagonal]
    ext s t
    by_cases h : s = t <;> simp [h, Matrix.sum_apply]
  rw [d, commute_iff_eq]
  ext s t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (transfer q N z s t)]
  by_cases nz : transfer q N z s t = 0
  · simp [nz]
  · rw [transfer_ice g q z N s t nz]

/-- The uniform Z-field term in the real model Hamiltonian commutes with
the transfer at every anisotropy and spectral parameter, for every field strength. -/
theorem axial_field_commute (p : Parameters) (hx : p.b 0 = 0) (hy : p.b 1 = 0) (q z : ℂ) (N : ℕ) :
    Commute (NoHigherLocalCharges.XXX.field p N) (transfer q N z) := by
  have diagZ : Pauli.Z.matrix = Matrix.diagonal (![1, -1] : Spin → ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  simpa [NoHigherLocalCharges.XXX.field, Fin.sum_univ_three, hx, hy, axis, diagZ] using
    (diagonal_field_commute (![1,-1] : Spin → ℂ) q z N).smul_left (p.b 2 : ℂ)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
