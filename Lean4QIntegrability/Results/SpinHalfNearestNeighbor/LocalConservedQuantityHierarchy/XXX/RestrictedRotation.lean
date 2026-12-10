module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.InsertionRotation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.RestrictedTransfer
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Rotating the allowed sites and the spin configurations transports every
coefficient of the restricted formal transfer by the same algebra equivalence. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries

/-- Transport spin operators to the coordinates in which site i reads old site r i. -/
noncomputable def siteRelabel {N} (r : Equiv.Perm (Fin N)) : Op Spin (Fin N) ≃ₐ[ℂ] Op Spin (Fin N) :=
  Matrix.reindexAlgEquiv ℂ ℂ (r.symm.arrowCongr (Equiv.refl Spin))

theorem siteRelabel_entry {N} (r : Equiv.Perm (Fin N)) (M : Op Spin (Fin N)) (s t : Fin N → Spin) :
    siteRelabel r M s t = M (s ∘ r.symm) (t ∘ r.symm) := rfl

/-- An old vertex in S is present precisely at its inverse image in the new coordinates. -/
def relabelSites {N} (r : Equiv.Perm (Fin N)) (S : Finset (Fin N)) : Finset (Fin N) :=
  S.map r.symm.toEmbedding

@[simp] theorem mem_relabelSites {N} (r : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (i : Fin N) :
    i ∈ relabelSites r S ↔ r i ∈ S := Finset.mem_map_equiv

private theorem sites_comp {N} (r : Equiv.Perm (Fin N)) (m : Fin N → Bool) :
    insertionSites (m ∘ r) = relabelSites r (insertionSites m) := by
  ext i
  simp [insertionSites]

private theorem count_comp {N} (r : Equiv.Perm (Fin N)) (m : Fin N → Bool) :
    insertionCount (m ∘ r) = insertionCount m := by
  rw [← insertionSites_card, ← insertionSites_card m, sites_comp, relabelSites, Finset.card_map]

private theorem insertion_relabel {N} (m : Fin (N + 1) → Bool) (k : ℕ) :
    siteRelabel (finRotate _ ^ k) (normalizedInsertion m) =
      normalizedInsertion (m ∘ (finRotate _ ^ k)) := by
  ext s t
  rw [siteRelabel_entry]
  let r := finRotate (N + 1) ^ k
  simpa only [r, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    (normalizedInsertion_rotate m (s ∘ r.symm) (t ∘ r.symm) k).symm

/-- Map the entire restricted transfer series by the operator algebra equivalence.
The allowed sites are pulled back under the same cyclic change of coordinates. -/
theorem restrictedTransfer_rotate {N} (S : Finset (Fin (N + 1))) (k : ℕ) :
    let r := finRotate (N + 1) ^ k
    PowerSeries.map (siteRelabel r).toRingHom (restrictedTransfer S) =
      restrictedTransfer (relabelSites r S) := by
  let r := finRotate (N + 1) ^ k
  let T := relabelSites r S
  let weight (m : Fin (N + 1) → Bool) : PowerSeries (Op Spin (Fin (N + 1))) :=
    if insertionSites m ⊆ T then C (normalizedInsertion m) * X ^ insertionCount m else 0
  calc
    PowerSeries.map (siteRelabel r).toRingHom (restrictedTransfer S) =
        ∑ m : Fin (N + 1) → Bool, weight (m ∘ r) := by
      rw [restrictedTransfer, map_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp only [weight, T, sites_comp, relabelSites, Finset.map_subset_map, count_comp]
      by_cases supported : insertionSites m ⊆ S
      · simp [supported, r, insertion_relabel]
      · simp [supported]
    _ = restrictedTransfer T := (r.symm.arrowCongr (Equiv.refl Bool)).sum_comp weight

/-- Coefficientwise covariance of the restricted transfer. -/
theorem restrictedTransfer_coeff_rotate {N} (S : Finset (Fin (N + 1))) (k n : ℕ) :
    let r := finRotate (N + 1) ^ k
    siteRelabel r (coeff n (restrictedTransfer S)) = coeff n (restrictedTransfer (relabelSites r S)) := by
  exact congrArg (coeff n) (restrictedTransfer_rotate S k)

/-- Moving any missing site to zero produces a regular cut for the fixed-cut product. -/
theorem restrictedTransfer_rotate_cut {N} (S : Finset (Fin (N + 1)))
    (cut : Fin (N + 1)) (missing : cut ∉ S) :
    let r := finRotate (N + 1) ^ cut.val
    0 ∉ relabelSites r S ∧ PowerSeries.map (siteRelabel r).toRingHom (restrictedTransfer S) =
      restrictedTransfer (relabelSites r S) := by
  constructor
  · rw [mem_relabelSites, Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
    exact missing
  · exact restrictedTransfer_rotate S cut.val

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
