module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.LogFront
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.GateCut

/-! A marked site may vary with the spectral parameter while every unmarked
site stays at the regular spectral point. The order of the physical row and
the side of the normalizing inverse agree with the homogeneous transfer. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin PolyAux)
open Matrix Polynomial

noncomputable section

def markedVertex {N : ℕ} (q : ℂ) (S : Finset (Fin N)) (i : Fin N) (s t : Spin) : PolyAux :=
  if i ∈ S then polyVertex q s t else (vertex q 1 s t).map C

def markedRow {N : ℕ} (q : ℂ) (S : Finset (Fin N)) (s t : Fin N → Spin) : PolyAux :=
  (List.ofFn fun i => markedVertex q S i (s i) (t i)).prod

/-- Turn on the spectral displacement only at the sites of S, then normalize
on the right by the inverse of the homogeneous regular transfer. -/
def restrictedPolynomial {N : ℕ} (q : ℂ) (S : Finset (Fin N)) :
    Matrix (Fin N → Spin) (Fin N → Spin) (Polynomial ℂ) :=
  (Matrix.of fun s t : Fin N → Spin => (markedRow q S s t).trace) *
    ((transfer q N 1)⁻¹).map C

def restrictedSeries {N : ℕ} (q : ℂ) (S : Finset (Fin N)) : PowerSeries (Op Spin (Fin N)) :=
  PowerSeries.mk (fun k => (restrictedPolynomial q S).map (fun p => p.coeff k))

theorem polyVertex_eval (q u : ℂ) (s t : Spin) :
    (polyVertex q s t).map (Polynomial.evalRingHom u) = vertex q (1 + u) s t := by
  ext a b
  simp only [Matrix.map_apply, polyVertex, vertex, map_add]
  split_ifs <;> simp [parallelPoly, antiparallelPoly, exchangePoly] <;> ring

private theorem markedVertex_eval {N : ℕ} (q u : ℂ) (S : Finset (Fin N)) (i : Fin N) (s t : Spin) :
    (markedVertex q S i s t).map (Polynomial.evalRingHom u) =
      gateSlice (rMatrix (0 : Fin 2) 1 q (if i ∈ S then 1 + u else 1)) s t := by
  have slice (z : ℂ) : vertex q z s t = gateSlice (rMatrix (0 : Fin 2) 1 q z) s t :=
    funext fun a => funext fun b => vertex_eq_rMatrix _ _ _ _ a b
  by_cases active : i ∈ S
  · simpa only [markedVertex, ite_true, active] using (polyVertex_eval q u s t).trans (slice _)
  · ext a b
    simp [markedVertex, active, ← slice]

/-- At each numerical displacement this is the actual inhomogeneous six-vertex
row, with one common regular normalizer at every marked set. -/
theorem restrictedPolynomial_eval {N : ℕ} (q u : ℂ) (S : Finset (Fin N)) :
    (restrictedPolynomial q S).map (Polynomial.evalRingHom u) =
      gateTransfer (fun i => rMatrix (0 : Fin 2) 1 q (if i ∈ S then 1 + u else 1)) * (transfer q N 1)⁻¹ := by
  rw [restrictedPolynomial, Matrix.map_mul]
  congr 1
  · ext s t
    change (Polynomial.evalRingHom u) (markedRow q S s t).trace = _
    rw [AddMonoidHom.map_trace]
    change ((markedRow q S s t).map (Polynomial.evalRingHom u)).trace =
      (gateRow _ s t).trace
    congr 1
    let φ : PolyAux →+* XXX.Aux := (Polynomial.evalRingHom u).mapMatrix
    change φ (List.ofFn _).prod = (List.ofFn _).prod
    rw [map_list_prod, List.map_ofFn]
    exact congrArg (fun f : Fin N → XXX.Aux => (List.ofFn f).prod)
      (funext fun i => markedVertex_eval q u S i (s i) (t i))
  · ext s t
    simp

theorem restrictedPolynomial_univ (q : ℂ) (N : ℕ) :
    restrictedPolynomial q (Finset.univ : Finset (Fin N)) = normalizedPolynomial q N := by
  apply Matrix.ext
  intro s t
  apply Polynomial.funext
  intro u
  have eq := restrictedPolynomial_eval q u (Finset.univ : Finset (Fin N))
  simp only [Finset.mem_univ, ite_true, gateTransfer_uniform, ← normalizedPolynomial_eval] at eq
  exact congrFun (congrFun eq s) t

theorem restrictedSeries_univ (q : ℂ) (N : ℕ) : restrictedSeries q (Finset.univ : Finset (Fin N)) = transferSeries q N := by
  rw [restrictedSeries, restrictedPolynomial_univ]
  rfl

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
