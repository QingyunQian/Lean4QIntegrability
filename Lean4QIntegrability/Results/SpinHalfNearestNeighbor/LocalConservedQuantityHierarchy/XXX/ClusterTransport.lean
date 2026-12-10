module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterSupport
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterReconstruction
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.RestrictedRotation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.SeparatedFactors

/-! Rotating a marked set transports its logarithmic difference. At a regular
cut the difference either comes from one window or vanishes by factorization. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries

/-- All subsets in the difference rotate with their marked sites. -/
theorem mixedLog_rotate {n : ℕ} (S : Finset (Fin (n + 1))) (m k : ℕ) :
    let r := finRotate (n + 1) ^ m
    siteRelabel r (mixedDifference S (fun T => finiteLogCoeff (restrictedTransfer T) k)) =
      mixedDifference (relabelSites r S) (fun T => finiteLogCoeff (restrictedTransfer T) k) := by
  let r := finRotate (n + 1) ^ m
  change siteRelabel r _ = _
  rw [mixedDifference_eq_complex, mixedDifference_eq_complex, map_sum]
  apply Finset.sum_equiv r.symm.finsetCongr
  · intro T
    simp [r, relabelSites, Equiv.finsetCongr_apply]
  · intro T _
    simp only [map_smul, Equiv.finsetCongr_apply, relabelSites, Finset.card_map]
    congr 1
    exact (finiteLogCoeff_map (siteRelabel r).toAlgHom (restrictedTransfer T) k).symm.trans
      (congrArg (fun F => finiteLogCoeff F k) (restrictedTransfer_rotate T m))

private theorem restricted_zero_of_cut {n : ℕ} (T : Finset (Fin (n + 1))) (cut : 0 ∉ T) :
    coeff 0 (restrictedTransfer T) = 1 := by
  rw [restrictedTransfer_cut T cut, coeff_zero_eq_constantCoeff_apply, map_list_prod, List.map_ofFn]
  have entry (i : Fin n) : constantCoeff (if i.succ ∈ T then
      1 + C (swap (B := Spin) i.castSucc i.succ) * X else 1) = 1 := by
    split <;> simp
  simp [Function.comp_def, entry]

/-- A gap between two nonempty groups of bonds kills the complete mixed difference. -/
private theorem mixedLog_gap {n : ℕ} {a b : Finset (Fin (n + 1))} (ha : a.Nonempty)
    (hb : b.Nonempty) (disjoint : Disjoint a b) (cut : 0 ∉ a ∪ b)
    (gap : ∀ x ∈ a, ∀ y ∈ b, x.val + 1 < y.val) (k : ℕ) :
    mixedDifference (a ∪ b) (fun T => finiteLogCoeff (restrictedTransfer T) k) = 0 := by
  have ca (t : Finset (Fin (n + 1))) : 0 ∉ t ∩ a := fun h =>
    cut (Finset.mem_union_left b (Finset.mem_inter.mp h).2)
  have cb (t : Finset (Fin (n + 1))) : 0 ∉ t ∩ b := fun h =>
    cut (Finset.mem_union_right a (Finset.mem_inter.mp h).2)
  have split (t : Finset (Fin (n + 1))) := restrictedTransfer_separated (ca t) (cb t)
    (fun x hx y hy => Or.inl (gap x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2))
  apply mixedDifference_log_of_factorization a b ha hb disjoint restrictedTransfer
    restrictedTransfer restrictedTransfer
  · intro t ht
    have eq : t ∩ a ∪ t ∩ b = t := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr ht]
    simpa only [eq] using (split t).1
  · exact fun t _ => ⟨restricted_zero_of_cut _ (ca t), restricted_zero_of_cut _ (cb t)⟩
  · exact fun t _ => (split t).2

/-- A regular cut reduces every small marked set to an embedded window or a zero summand. -/
theorem mixedLog_mem_range_cut {n k : ℕ} (S : Finset (Fin (n + 1))) (cut : 0 ∉ S)
    (small : S.card ≤ k) (room : k + 1 ≤ n + 1) :
    mixedDifference S (fun T => finiteLogCoeff (restrictedTransfer T) k) ∈
      Chain.rangeLE Spin .periodic (n + 1) (k + 1) := by
  rcases window_or_separated_of_cut S cut small room with ⟨start, inside⟩ | ⟨a, b, ha, hb, hd, rfl, gap⟩
  · rw [mixedDifference_eq_complex]
    apply Submodule.sum_mem
    intro T ht
    apply Submodule.smul_mem
    obtain ⟨B, eq⟩ := finiteLogCoeff_in_window cut (Finset.mem_powerset.mp ht) inside k
    rw [← eq]
    exact Chain.embed_shift_mem_rangeLE room le_rfl (Finset.mem_univ start) B
  · rw [mixedLog_gap ha hb hd cut gap]
    exact Submodule.zero_mem _

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
