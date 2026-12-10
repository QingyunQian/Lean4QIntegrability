module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.PhysicalTop
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.PhysicalElimination

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian)

/-- For an invertible planar exchange and a nonzero in-plane field along X,
every site-dependent local charge loses its outermost range above two. -/
theorem canonical_drop {N n} (room : 2 * (n + 3) + 2 ≤ N) (p : Parameters)
    (B : Blockˣ) (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0) (hx : p.b 0 ≠ 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q) :
    Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) := by
  obtain ⟨shape, move⟩ := physical_top (by omega) p B ex hQ
  exact drop_of_topBlock (by omega) hQ.1 shape (physical_top_zero room p B ex hy hx hQ shape move)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
