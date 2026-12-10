module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.TransferField
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

/-! Regular additive six-vertex transfer at the negative isotropic endpoint.
Resolving the common zero at q = −1, z = 1 gives the weights (1−u,u,1);
this construction uses the same vertex at each site of an odd or even ring. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin Aux)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters)
noncomputable section

/-- Auxiliary matrix of a spin-preserving vertex with the three symmetric six-vertex weights. -/
def weights (a b c : ℂ) (s t : Spin) : Aux := fun x y =>
  (if x = y ∧ s = t then if x = s then a else b else 0) +
    (if x = t ∧ y = s ∧ x ≠ s then c else 0)

/-- The three additive endpoint weights are 1−u, u and 1. -/
def vertex (u : ℂ) (s t : Spin) : Aux := weights (1 - u) u 1 s t

/-- Auxiliary trace of the ordered homogeneous row at the negative XXZ endpoint. -/
def transfer (N : ℕ) (u : ℂ) : Op Spin (Fin N) := fun s t =>
  Matrix.trace ((List.ofFn fun i => vertex u (s i) (t i)).prod)

/-- The regular endpoint vertex exchanges physical and auxiliary spins. -/
theorem vertex_zero (s t : Spin) : vertex 0 s t = XXX.vertex 0 s t := by
  ext a b
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;> simp [vertex, weights, XXX.vertex]

private theorem rational_product (N : ℕ) (s t : Fin N → Spin) :
    (List.ofFn fun i => XXX.vertex 0 (s i) (t i)).prod = XXX.rowMonodromy 0 N s t := by
  induction N with
  | zero => simp [XXX.rowMonodromy]
  | succ N ih => rw [List.ofFn_succ, List.prod_cons, XXX.rowMonodromy, ← ih]; rfl

/-- The regular value agrees with the rational transfer's cyclic translation. -/
theorem transfer_zero (N : ℕ) : transfer N 0 = XXX.transfer N 0 := by
  ext s t
  simp only [transfer, vertex_zero, rational_product, XXX.transfer]

private def resolvedVertex (q u : ℂ) (s t : Spin) : Aux :=
  weights (-(q - 1 + 2*q^2*u + q^2*(q+1)*u^2) / 2)
    (-(q*(2*u + (q+1)*u^2)) / 2) (-(q-1)*(1+(q+1)*u) / 2) s t

private theorem resolved_at_endpoint (u : ℂ) (s t : Spin) :
    resolvedVertex (-1) u s t = vertex u s t := by
  unfold resolvedVertex vertex
  congr 1 <;> ring

private theorem resolve_vertex (q u : ℂ) (s t : Spin) :
    XXZAxialField.vertex q (1 + (q+1)*u) s t = (-2*(q+1)) • resolvedVertex q u s t := by
  ext a b
  simp only [XXZAxialField.vertex, resolvedVertex, weights, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def resolved (N : ℕ) (q u : ℂ) : Op Spin (Fin N) := fun s t =>
  Matrix.trace ((List.ofFn fun i => resolvedVertex q u (s i) (t i)).prod)

private theorem resolve_row (N : ℕ) (q u : ℂ) (s t : Fin N → Spin) :
    XXZAxialField.rowMonodromy q (1+(q+1)*u) N s t =
      (-2*(q+1))^N • (List.ofFn fun i => resolvedVertex q u (s i) (t i)).prod := by
  induction N with
  | zero => simp [XXZAxialField.rowMonodromy]
  | succ N ih =>
    rw [XXZAxialField.rowMonodromy, resolve_vertex, ih, List.ofFn_succ, List.prod_cons,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ' _ N]
    rfl

private theorem resolve_transfer (N : ℕ) (q u : ℂ) :
    XXZAxialField.transfer q N (1+(q+1)*u) = (-2*(q+1))^N • resolved N q u := by
  ext s t
  simp only [XXZAxialField.transfer, resolve_row, Matrix.trace_smul, Matrix.smul_apply, resolved]

private theorem resolved_endpoint (N : ℕ) (u : ℂ) : resolved N (-1) u = transfer N u := by
  ext s t
  simp only [resolved, transfer, resolved_at_endpoint]

private theorem continuous_resolved (N : ℕ) (u : ℂ) : Continuous (fun q => resolved N q u) := by
  apply continuous_matrix
  intro s t
  apply Continuous.matrix_trace
  change Continuous (fun q => (List.ofFn fun i => resolvedVertex q u (s i) (t i)).prod)
  induction N with
  | zero => simpa only [List.ofFn_zero, List.prod_nil] using (continuous_const : Continuous (fun _ : ℂ => (1 : Aux)))
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    apply Continuous.matrix_mul _ (ih (Fin.tail s) (Fin.tail t))
    apply continuous_matrix
    intro a b
    simp only [resolvedVertex, weights]
    split_ifs <;> fun_prop

private theorem at_endpoint {A : Type*} [TopologicalSpace A] [T2Space A] {f g : ℂ → A}
    (cf : Continuous f) (cg : Continuous g) (eq : ∀ q : ℂ, q ≠ -1 → f q = g q) :
    f (-1) = g (-1) := by
  classical
  have dense := (dense_univ : Dense (Set.univ : Set ℂ)).sdiff_finset {-1}
  have away : Set.EqOn f g (Set.univ \ (↑({-1} : Finset ℂ) : Set ℂ)) :=
    fun q h => eq q (by simpa using h.2)
  exact away.closure cf cg (dense _)

private theorem scale_ne {q : ℂ} (hq : q ≠ -1) (N : ℕ) : (-2*(q+1))^N ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (by norm_num) (fun h => hq (by linear_combination h)))

/-- Blow up the multiplicative spectral parameter as z = 1 + (q+1)u, and divide
out the common vertex zero at each site. The limit is the additive endpoint transfer. -/
theorem tendsto_scaled_transfer (N : ℕ) (u : ℂ) :
    Filter.Tendsto (fun q : ℂ => ((-2*(q+1))^N)⁻¹ • XXZAxialField.transfer q N (1+(q+1)*u))
      (nhdsWithin (-1) ({-1} : Set ℂ)ᶜ) (nhds (transfer N u)) := by
  rw [← resolved_endpoint]
  apply Filter.Tendsto.congr' _ ((continuous_resolved N u).continuousAt.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with q h
  have ne : q ≠ -1 := h
  rw [resolve_transfer, smul_smul, inv_mul_cancel₀ (scale_ne ne N), one_smul]

/-- The additive endpoint transfer matrices commute at all complex spectral parameters,
on every odd or even finite periodic chain. -/
theorem transfer_commute (N : ℕ) (u v : ℂ) : Commute (transfer N u) (transfer N v) := by
  rw [← resolved_endpoint N u, ← resolved_endpoint N v, commute_iff_eq]
  apply at_endpoint ((continuous_resolved N u).mul (continuous_resolved N v))
    ((continuous_resolved N v).mul (continuous_resolved N u))
  intro q hq
  have e := (XXZAxialField.transfer_commute q N (1+(q+1)*u) (1+(q+1)*v)).eq
  rw [resolve_transfer, resolve_transfer] at e
  ext s t
  have entry := congrArg (fun M : Op Spin (Fin N) => M s t) e
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at entry
  exact mul_left_cancel₀ (scale_ne hq N) (mul_left_cancel₀ (scale_ne hq N) entry)

/-- A spatially uniform axial field of any strength commutes with the endpoint family. -/
theorem axial_field_commute (p : Parameters) (hx : p.b 0 = 0) (hy : p.b 1 = 0) (z : ℂ) (N : ℕ) :
    Commute (NoHigherLocalCharges.XXX.field p N) (transfer N z) := by
  rw [← resolved_endpoint N z, commute_iff_eq]
  apply at_endpoint (continuous_const.mul (continuous_resolved N z))
    ((continuous_resolved N z).mul continuous_const)
  intro q hq
  have e := (XXZAxialField.axial_field_commute p hx hy q (1+(q+1)*z) N).eq
  rw [resolve_transfer] at e
  ext s t
  have entry := congrArg (fun M : Op Spin (Fin N) => M s t) e
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at entry
  exact mul_left_cancel₀ (scale_ne hq N) entry

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
