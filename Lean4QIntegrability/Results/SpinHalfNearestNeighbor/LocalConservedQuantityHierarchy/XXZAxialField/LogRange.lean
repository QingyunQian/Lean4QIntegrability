module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.CutWindows
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RestrictedRotation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.SeparatedSeries
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.MarkedDegree
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterRelabel

/-! Rotating a marked set transports its logarithmic difference. At a regular
cut the difference either comes from one window or vanishes by factorization. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open PowerSeries
open XXX (Spin finiteLogCoeff siteRelabel mixedDifference relabelSites mixedDifference_eq_complex
  finiteLogCoeff_map mixedDifference_log_of_factorization window_or_separated_of_cut)

/-- All subsets in the difference rotate with their marked sites. -/
theorem mixedLog_rotate {n : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (S : Finset (Fin (n + 1))) (m k : ℕ) :
    let r := finRotate (n + 1) ^ m
    siteRelabel r (mixedDifference S (fun T => finiteLogCoeff (restrictedSeries q T) k)) =
      mixedDifference (relabelSites r S) (fun T => finiteLogCoeff (restrictedSeries q T) k) := by
  let r := finRotate (n + 1) ^ m
  change siteRelabel r _ = _
  rw [mixedDifference_eq_complex, mixedDifference_eq_complex, map_sum]
  apply Finset.sum_equiv r.symm.finsetCongr
  · intro T
    simp [r, relabelSites, Equiv.finsetCongr_apply]
  · intro T _
    simp only [map_smul, Equiv.finsetCongr_apply, relabelSites, Finset.card_map]
    apply congrArg (fun A : Op Spin (Fin (n + 1)) => ((-1 : ℂ) ^ (S.card - T.card)) • A)
    exact (finiteLogCoeff_map (siteRelabel r).toAlgHom (restrictedSeries q T) k).symm.trans
      (congrArg (fun F => finiteLogCoeff F k) (restrictedSeries_rotate q hq T m))

/-- A gap between two nonempty groups of bonds kills the complete mixed difference. -/
private theorem mixedLog_gap {n : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) {a b : Finset (Fin (n + 1))} (ha : a.Nonempty)
    (hb : b.Nonempty) (disjoint : Disjoint a b) (cut : 0 ∉ a ∪ b)
    (gap : ∀ x ∈ a, ∀ y ∈ b, x.val + 1 < y.val) (k : ℕ) :
    mixedDifference (a ∪ b) (fun T => finiteLogCoeff (restrictedSeries q T) k) = 0 := by
  have ca (t : Finset (Fin (n + 1))) : 0 ∉ t ∩ a := fun h =>
    cut (Finset.mem_union_left b (Finset.mem_inter.mp h).2)
  have cb (t : Finset (Fin (n + 1))) : 0 ∉ t ∩ b := fun h =>
    cut (Finset.mem_union_right a (Finset.mem_inter.mp h).2)
  have split (t : Finset (Fin (n + 1))) := restrictedSeries_separated q hq (ca t) (cb t)
    (fun x hx y hy => Or.inl (gap x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2))
  apply mixedDifference_log_of_factorization a b ha hb disjoint (restrictedSeries q)
    (restrictedSeries q) (restrictedSeries q)
  · intro t ht
    have eq : t ∩ a ∪ t ∩ b = t := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr ht]
    simpa only [eq] using (split t).1
  · exact fun t _ => ⟨restrictedSeries_unit_of_cut q hq _ (ca t), restrictedSeries_unit_of_cut q hq _ (cb t)⟩
  · exact fun t _ => (split t).2

/-- A regular cut reduces every small marked set to an embedded window or a zero summand. -/
theorem mixedLog_mem_range_cut {n k : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (S : Finset (Fin (n + 1))) (cut : 0 ∉ S)
    (small : S.card ≤ k) (room : k + 1 ≤ n + 1) :
    mixedDifference S (fun T => finiteLogCoeff (restrictedSeries q T) k) ∈
      Chain.rangeLE Spin .periodic (n + 1) (k + 1) := by
  rcases window_or_separated_of_cut S cut small room with ⟨start, inside⟩ | ⟨a, b, ha, hb, hd, rfl, gap⟩
  · rw [mixedDifference_eq_complex]
    apply Submodule.sum_mem
    intro T ht
    apply Submodule.smul_mem
    obtain ⟨B, eq⟩ := finiteLogCoeff_in_window q hq cut (Finset.mem_powerset.mp ht) inside k
    rw [← eq]
    exact Chain.embed_shift_mem_rangeLE room le_rfl (Finset.mem_univ start) B
  · rw [mixedLog_gap q hq ha hb hd cut gap]
    exact Submodule.zero_mem _

/-- On a ring with at least k+1 sites, an order-k cluster has a missing site.
Cutting there preserves the periodic range and places every connected contribution
in a window of at most k+1 sites. -/
theorem logCoeff_mem_range {N k : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (room : k + 1 ≤ N) :
    logCoeff q N k ∈ Chain.rangeLE Spin .periodic N (k + 1) := by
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
    apply (XXX.siteRelabel_mem_rangeLE_iff c.val _).mp
    rw [mixedLog_rotate q hq]
    apply mixedLog_mem_range_cut q hq _ (XXX.restrictedTransfer_rotate_cut S c hc).1 _ room
    simpa [relabelSites] using small

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
