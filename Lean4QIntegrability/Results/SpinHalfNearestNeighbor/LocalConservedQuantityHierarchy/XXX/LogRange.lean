module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterTransport
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterRelabel

/-! Locality of every coefficient of the logarithm of the physical XXX transfer. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

/-- On a ring with at least k+1 sites, an order-k cluster has a missing site.
Cutting there preserves the periodic range and places every connected contribution
in a window of at most k+1 sites. -/
theorem logCoeff_mem_range {N k : ℕ} (room : k + 1 ≤ N) :
    logCoeff N k ∈ Chain.rangeLE Spin .periodic N (k + 1) := by
  classical
  cases N with
  | zero => omega
  | succ n =>
    rw [logCoeff_bounded_mixed]
    apply Submodule.sum_mem
    intro S hS
    have small := (Finset.mem_filter.mp hS).2
    have missing : ∃ c : Fin (n + 1), c ∉ S := by
      by_contra! h
      have all : S = Finset.univ := Finset.eq_univ_of_forall h
      rw [all, Finset.card_univ, Fintype.card_fin] at small
      omega
    obtain ⟨c, hc⟩ := missing
    apply (siteRelabel_mem_rangeLE_iff c.val _).mp
    rw [mixedLog_rotate]
    apply mixedLog_mem_range_cut _ (restrictedTransfer_rotate_cut S c hc).1 _ room
    simpa [relabelSites] using small

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
