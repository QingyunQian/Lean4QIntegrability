module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RestrictedSeries
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.RestrictedRotation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RowProduct

/-! Rotating an inhomogeneous six-vertex row cyclically permutes the auxiliary
product. The homogeneous regular matrix and its right inverse are invariant. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux siteRelabel relabelSites)

/-- The auxiliary trace transports any family of physical vertices under a cyclic change of starting point. -/
private theorem relabel_gate {N} (V : Fin (N + 1) → PhysicalGate) (k : ℕ) :
    let r := finRotate (N + 1) ^ k
    siteRelabel r (gateTransfer V) = gateTransfer (V ∘ r) := by
  let r := finRotate (N + 1) ^ k
  ext s t
  change (List.ofFn fun i => gateSlice (V i) (s (r.symm i)) (t (r.symm i))).prod.trace =
    (List.ofFn fun i => gateSlice (V (r i)) (s i) (t i)).prod.trace
  symm
  simpa only [Function.comp_def, r, Equiv.symm_apply_apply] using
    trace_product_rotate (fun i => gateSlice (V i) (s (r.symm i)) (t (r.symm i))) k

private theorem relabel_regular_inverse (q : ℂ) {N} (k : ℕ) :
    let r := finRotate (N + 1) ^ k
    siteRelabel r (transfer q (N + 1) 1)⁻¹ = (transfer q (N + 1) 1)⁻¹ := by
  let r := finRotate (N + 1) ^ k
  let M := transfer q (N + 1) 1
  have invariant : siteRelabel r M = M := by
    change siteRelabel r (transfer q (N + 1) 1) = _
    rw [← gateTransfer_uniform]
    exact (relabel_gate _ k).trans (gateTransfer_uniform q 1 _)
  let e := r.symm.arrowCongr (Equiv.refl Spin)
  change Matrix.reindex e e M⁻¹ = M⁻¹
  rw [← Matrix.inv_reindex, show Matrix.reindex e e M = M from invariant]

/-- At each Taylor order, relabeling the spin configurations rotates exactly
the set of vertices whose spectral parameter is displaced. -/
public theorem restrictedSeries_rotate {N} (q : ℂ) (_hq : q ^ 2 - 1 ≠ 0)
    (S : Finset (Fin (N + 1))) (k : ℕ) :
    let r := finRotate (N + 1) ^ k
    PowerSeries.map (siteRelabel r).toRingHom (restrictedSeries q S) =
      restrictedSeries q (relabelSites r S) := by
  let r := finRotate (N + 1) ^ k
  let T := relabelSites r S
  have eval (u : ℂ) :
      siteRelabel r ((restrictedPolynomial q S).map (Polynomial.evalRingHom u)) =
        (restrictedPolynomial q T).map (Polynomial.evalRingHom u) := by
    rw [restrictedPolynomial_eval, restrictedPolynomial_eval, map_mul, relabel_regular_inverse,
      relabel_gate]
    congr 2
    funext j
    simp [T, r, Function.comp_apply]
  have entry (s t : Fin (N + 1) → Spin) :
      restrictedPolynomial q S (s ∘ r.symm) (t ∘ r.symm) = restrictedPolynomial q T s t := by
    apply Polynomial.funext
    intro u
    exact congrFun (congrFun (eval u) s) t
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map]
  simp only [restrictedSeries, PowerSeries.coeff_mk]
  ext s t
  exact congrArg (fun P : Polynomial ℂ => P.coeff n) (entry s t)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
