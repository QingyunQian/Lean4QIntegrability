module

public import Lean4QIntegrability.Core.Blockade.WordAction

/-! # Möbius coefficients of a physical flip times an arbitrary matrix -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Function

variable {L : ℕ}

variable {i : Fin L} {U V : Basis .periodic L}

theorem flip_transpose {b : Boundary} (i : Fin L) :
    (flip b i).transpose = flip b i := by
  ext x y
  rw [Matrix.transpose_apply, flip_entry, flip_entry]
  have swap {z w : Basis b L} (h : ChangesAt i z w) : ChangesAt i w z :=
    ⟨fun j hj => (h.1 j hj).symm, h.2.symm⟩
  congr 1
  exact propext ⟨swap, swap⟩

theorem wordCoeff_transpose {b : Boundary} (X Y : Basis b L) (Q : Phys b L) :
    wordCoeff X Y Q.transpose = wordCoeff Y X Q := by
  rw [wordCoeff_apply, wordCoeff_apply, show commonSites X Y = commonSites Y X from
    Finset.inter_comm _ _]
  rfl

theorem atomCoeffs_transpose {b : Boundary} (Q : Phys b L) (u v : Bits L) :
    atomCoeffs Q.transpose u v = atomCoeffs Q v u := by
  by_cases hu : Legal b u
  · by_cases hv : Legal b v
    · simp only [atomCoeffs, atomCoeff_of_legal hu hv, atomCoeff_of_legal hv hu,
        wordCoeff_transpose]
    simp [atomCoeffs, atomCoeff_eq_zero_of_not_legal_left hv,
      atomCoeff_eq_zero_of_not_legal_right _ hv]
  simp [atomCoeffs, atomCoeff_eq_zero_of_not_legal_left hu,
    atomCoeff_eq_zero_of_not_legal_right _ hu]

theorem flip_mul_entry (Q : Phys .periodic L) (Y : Basis .periodic L)
    (h : ChangesAt i U V) : (flip .periodic i * Q) U Y = Q V Y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem V (Finset.mem_univ V),
    flip_entry, ite_eq_left h, one_mul]
  intro z _ hz
  rw [flip_entry, ite_eq_right, zero_mul]
  intro g
  apply hz
  apply Subtype.ext
  funext j
  by_cases he : i = j
  · subst j
    have hv := h.2
    have hZ := g.2
    omega
  exact (g.1 j he).symm.trans (h.1 j he)

private theorem clear_one (x : Basis .periodic L) (i : Fin L) :
    (eraseSites x {i}).val = update x.val i 0 := by
  funext j
  by_cases e : j = i <;> simp [e]

private theorem clear_common (X Y : Basis .periodic L) (s : Finset (Fin L)) :
    commonSites (eraseSites X s) (eraseSites Y s) = commonSites X Y \ s := by
  ext t
  by_cases h : t ∈ s <;> simp [h]

private theorem clear_union (X : Basis .periodic L) (s t : Finset (Fin L)) :
    eraseSites (eraseSites X s) t = eraseSites X (s ∪ t) := by
  apply Subtype.ext
  funext j
  by_cases h : j ∈ s <;> simp [h]

variable [NeZero L]

private theorem offset_next (i : Fin L) : Chain.offset i 1 = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % L = (i.val + 1 % L) % L
  simp

private theorem right_ne (hl : 2 ≤ L) (i : Fin L) : i + 1 ≠ i := by
  have z : Chain.offset i 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  exact fun h => (by decide : (1 : Fin 2) ≠ 0) ((Chain.shift i hl).injective
    ((offset_next i).trans (h.trans z.symm)))

private theorem left_ne (hl : 2 ≤ L) (i : Fin L) : i - 1 ≠ i := by
  intro e
  have h := right_ne hl (i - 1)
  rw [sub_add_cancel] at h
  exact h e.symm

theorem Legal.vacantNeighbors {u : Bits L} (hu : Legal .periodic u)
    {i : Fin L} (hi : u i = 1) : vacantNeighbors i u := by
  have left := hu (i - 1) (Finset.mem_univ _)
  have right := hu i (Finset.mem_univ _)
  rw [offset_next, sub_add_cancel] at left
  rw [offset_next] at right
  exact ⟨left.resolve_right (by omega), right.resolve_left (by omega)⟩

private theorem update_legal (hl : 2 ≤ L) (i : Fin L) (x : Basis .periodic L)
    (h : vacantNeighbors i x.val) (a : Fin 2) : Legal .periodic (update x.val i a) := by
  intro j hj
  rw [offset_next]
  by_cases e : j = i
  · subst j
    exact Or.inr (by rw [update_of_ne (right_ne hl _), h.2])
  by_cases f : j + 1 = i
  · have g : j = i - 1 := eq_sub_iff_add_eq.mpr f
    exact Or.inl (by rw [update_of_ne e, g, h.1])
  rw [update_of_ne e, update_of_ne f, ← offset_next]
  exact x.property j hj

private theorem update_legal_iff (hl : 2 ≤ L) (i : Fin L) (x : Basis .periodic L) :
    Legal .periodic (update x.val i 1) ↔ vacantNeighbors i x.val := by
  refine ⟨fun h => ?_, fun h => update_legal hl i x h 1⟩
  have free := h.vacantNeighbors (i := i) (by simp)
  simpa only [vacantNeighbors, update_of_ne (left_ne hl _), update_of_ne (right_ne hl _)]
    using free

private theorem blocked_entry (hl : 2 ≤ L) (Q : Phys .periodic L) (X Y : Basis .periodic L)
    (h : ¬ vacantNeighbors i X.val) : (flip .periodic i * Q) X Y = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  rw [flip_entry, ite_eq_right, zero_mul]
  intro g
  have hx : X.val i ≠ 1 := fun e => h (X.property.vacantNeighbors e)
  have ne := g.2
  have hz := z.property.vacantNeighbors (show z.val i = 1 by omega)
  exact h ⟨(g.1 _ (left_ne hl _).symm).trans hz.1,
    (g.1 _ (right_ne hl _).symm).trans hz.2⟩

omit [NeZero L] in
private theorem change_erased {s : Finset (Fin L)} (hi : i ∉ s) (hU : U.val i = 1) :
    ChangesAt i (eraseSites U s) (eraseSites (eraseSites U {i}) s) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · simp [hj.symm]
  · simp [hi, hU]

/-- Möbius sum over a specified subset of the common sites. -/
private def partialWordCoeff (S : Finset (Fin L)) (X Y : Basis .periodic L) (Q : Phys .periodic L) : ℂ :=
  ∑ s ∈ S.powerset, (-1 : ℂ) ^ s.card * Q (eraseSites X s) (eraseSites Y s)

omit [NeZero L] in
private theorem diff_insert {S : Finset (Fin L)} (hi : i ∉ S) (X Y : Basis .periodic L)
    (Q : Phys .periodic L) :
    partialWordCoeff (insert i S) X Y Q = partialWordCoeff S X Y Q - partialWordCoeff S (eraseSites X {i}) (eraseSites Y {i}) Q := by
  unfold partialWordCoeff
  rw [Finset.sum_powerset_insert hi, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have no := Finset.notMem_of_mem_powerset_of_notMem hs hi
  rw [Finset.card_insert_of_notMem no, pow_succ, clear_union, clear_union]
  simp

omit [NeZero L] in
private theorem diff_remove {S : Finset (Fin L)} (hi : i ∉ S) (hU : U.val i = 1)
    (Y : Basis .periodic L) (Q : Phys .periodic L) :
    partialWordCoeff S U Y (flip .periodic i * Q) = partialWordCoeff S (eraseSites U {i}) Y Q := by
  apply Finset.sum_congr rfl
  intro s hs
  have no := Finset.notMem_of_mem_powerset_of_notMem hs hi
  rw [flip_mul_entry Q _ (change_erased no hU)]

omit [NeZero L] in
private theorem diff_restore {S : Finset (Fin L)} (hi : i ∉ S) (hU : U.val i = 1)
    (Y : Basis .periodic L) (Q : Phys .periodic L) :
    partialWordCoeff S (eraseSites U {i}) Y (flip .periodic i * Q) = partialWordCoeff S U Y Q := by
  apply Finset.sum_congr rfl
  intro s hs
  have no := Finset.notMem_of_mem_powerset_of_notMem hs hi
  have h := change_erased no hU
  rw [flip_mul_entry Q _ (show ChangesAt i (eraseSites (eraseSites U {i}) s) (eraseSites U s)
    from ⟨fun j hj => (h.1 j hj).symm, h.2.symm⟩)]

omit [NeZero L] in
private theorem common_left (X Y : Basis .periodic L) (i : Fin L) :
    commonSites (eraseSites X {i}) Y = (commonSites X Y).erase i := by
  ext j
  by_cases e : j = i <;> simp [e]

omit [NeZero L] in
private theorem common_right (X Y : Basis .periodic L) (i : Fin L) :
    commonSites X (eraseSites Y {i}) = (commonSites X Y).erase i := by
  ext j
  by_cases e : j = i <;> simp [e]

omit [NeZero L] in
private theorem atomCoeffs_legal (Q : Phys .periodic L) (X Y : Basis .periodic L) :
    atomCoeffs Q X.val Y.val = partialWordCoeff (commonSites X Y) X Y Q := by
  rw [atomCoeffs, atomCoeff_of_legal X.property Y.property]
  rfl

omit [NeZero L] in
/-- With an occupied output site and an empty input site the only source is
the word with both sites empty. -/
theorem wordCoeff_flip_mul_10 (hu : U.val i = 1) (hv : V.val i = 0) (Q : Phys .periodic L) :
    wordCoeff U V (flip .periodic i * Q) = atomCoeffs Q (update U.val i 0) V.val := by
  have no : i ∉ commonSites U V := by simp [hv]
  rw [← clear_one, atomCoeffs_legal, common_left, Finset.erase_eq_of_notMem no]
  exact diff_remove no hu V Q

omit [NeZero L] in
/-- At a number letter the two orientations of the source flip occur with
opposite signs in the finite difference. -/
theorem wordCoeff_flip_mul_11 (hu : U.val i = 1) (hv : V.val i = 1) (Q : Phys .periodic L) :
    wordCoeff U V (flip .periodic i * Q) =
      atomCoeffs Q (update U.val i 0) V.val - atomCoeffs Q U.val (update V.val i 0) := by
  have both : i ∈ commonSites U V := mem_commonSites.mpr ⟨hu, hv⟩
  change partialWordCoeff (commonSites U V) U V _ = _
  rw [← Finset.insert_erase both, diff_insert (Finset.notMem_erase _ _),
    diff_remove (Finset.notMem_erase _ _) hu, diff_restore (Finset.notMem_erase _ _) hu,
    ← clear_one, ← clear_one, atomCoeffs_legal, atomCoeffs_legal, common_left, common_right]

omit [NeZero L] in
private theorem restore_site (hu : U.val i = 0) (h : Legal .periodic (update U.val i 1)) :
    eraseSites ⟨update U.val i 1, h⟩ {i} = U := by
  apply Subtype.ext
  rw [clear_one]
  change update (update U.val i 1) i 0 = _
  rw [update_idem, ← hu, update_eq_self]

omit [NeZero L] in
private theorem insert_common (hu : U.val i = 0) (hv : V.val i = 1)
    (h : Legal .periodic (update U.val i 1)) :
    commonSites ⟨update U.val i 1, h⟩ V = insert i (commonSites U V) := by
  ext j
  by_cases e : j = i <;> simp [e, hv, hu]

/-- For an empty output and occupied input, a neighboring particle on the
output blocks every term of the finite difference. -/
theorem wordCoeff_flip_mul_01 (hl : 2 ≤ L) (hu : U.val i = 0) (hv : V.val i = 1)
    (Q : Phys .periodic L) :
    wordCoeff U V (flip .periodic i * Q) = atomCoeffs Q (update U.val i 1) V.val +
      (if vacantNeighbors i U.val then atomCoeffs Q U.val (update V.val i 0) else 0) := by
  have no : i ∉ commonSites U V := by simp [hu]
  by_cases free : vacantNeighbors i U.val
  · have legal := (update_legal_iff hl i U).mpr free
    let X : Basis .periodic L := ⟨update U.val i 1, legal⟩
    have hx : X.val i = 1 := update_self ..
    have erased : eraseSites X {i} = U := restore_site hu legal
    have insert : commonSites X V = insert i (commonSites U V) := insert_common hu hv legal
    change partialWordCoeff (commonSites U V) U V _ = atomCoeffs Q X.val V.val + _
    rw [ite_eq_left free, atomCoeffs_legal, insert, diff_insert no, erased,
      ← clear_one, atomCoeffs_legal, common_right, Finset.erase_eq_of_notMem no, sub_add_cancel]
    exact (congrArg (fun z => partialWordCoeff (commonSites U V) z V (flip .periodic i * Q))
      erased.symm).trans (diff_restore no hx _ Q)
  · have bad := mt (update_legal_iff hl i U).mp free
    rw [ite_eq_right free, add_zero, atomCoeffs, atomCoeff_eq_zero_of_not_legal_left bad,
      LinearMap.zero_apply, wordCoeff_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have empty := V.property.vacantNeighbors hv
    have noErase {j} (hj : V.val j = 0) : j ∉ s := fun e =>
      (by have := (mem_commonSites.mp (Finset.mem_powerset.mp hs e)).2; omega)
    rw [blocked_entry hl, mul_zero]
    simpa only [vacantNeighbors, eraseSites_apply, ite_eq_right (noErase empty.1),
      ite_eq_right (noErase empty.2)] using free

omit [NeZero L] in
/-- Restrict the finite difference to subsets containing all forced sites.
Their signs factor out when passing to the remaining sites. -/
private theorem forced_sites {T C : Finset (Fin L)} (sub : T ⊆ C)
    (X Y : Basis .periodic L) (A : Phys .periodic L)
    (zero : ∀ s ⊆ C, ¬ T ⊆ s → A (eraseSites X s) (eraseSites Y s) = 0) :
    partialWordCoeff C X Y A = (-1 : ℂ) ^ T.card * partialWordCoeff (C \ T) (eraseSites X T) (eraseSites Y T) A := by
  have dis {s} (h : s ∈ (C \ T).powerset) : Disjoint T s :=
    Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp h)
  unfold partialWordCoeff
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_of_injOn (fun s => T ∪ s) ?_ ?_ ?_ ?_
  · intro s hs t ht e
    exact (Finset.union_sdiff_cancel_left (dis hs)).symm.trans
      ((congrArg (fun r => r \ T) e).trans (Finset.union_sdiff_cancel_left (dis ht)))
  · intro s hs
    exact Finset.mem_powerset.mpr (Finset.union_subset sub
      ((Finset.mem_powerset.mp hs).trans Finset.sdiff_subset))
  · intro s hs out
    rw [zero s (Finset.mem_powerset.mp hs), mul_zero]
    intro h
    exact out ⟨s \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
      (Finset.mem_powerset.mp hs) (Finset.Subset.refl T)), Finset.union_sdiff_of_subset h⟩
  · intro s hs
    rw [clear_union, clear_union, Finset.card_union_of_disjoint (dis hs), pow_add, mul_assoc]

private theorem empty_no_numbers (hl : 2 ≤ L) (hu : U.val i = 0) (hv : V.val i = 0)
    (no : i - 1 ∉ commonSites U V ∧ i + 1 ∉ commonSites U V) (Q : Phys .periodic L) :
    partialWordCoeff (commonSites U V) U V (flip .periodic i * Q) =
      atomCoeffs Q (update U.val i 1) V.val := by
  have hi : i ∉ commonSites U V := by simp [hu]
  by_cases h : Legal .periodic (update U.val i 1)
  · let X : Basis .periodic L := ⟨update U.val i 1, h⟩
    have hx : X.val i = 1 := update_self ..
    have eq : commonSites X V = commonSites U V := by
      ext j
      by_cases e : j = i <;> simp [e, X, hv]
    change _ = atomCoeffs Q X.val V.val
    rw [atomCoeffs_legal, eq]
    exact (congrArg (fun z => partialWordCoeff (commonSites U V) z V (flip .periodic i * Q))
      (restore_site hu h).symm).trans (diff_restore hi hx _ Q)
  · rw [atomCoeffs, atomCoeff_eq_zero_of_not_legal_left h, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have left := Finset.notMem_of_mem_powerset_of_notMem hs no.1
    have right := Finset.notMem_of_mem_powerset_of_notMem hs no.2
    rw [blocked_entry hl, mul_zero]
    simpa only [vacantNeighbors, eraseSites_apply, ite_eq_right left, ite_eq_right right]
      using mt (update_legal_iff hl i U).mpr h

/-- With the identity at the target site, every neighboring number letter must
be erased. Their count determines the sign. An illegal source contributes zero. -/
theorem wordCoeff_flip_mul_00 (hl : 2 ≤ L) (hu : U.val i = 0) (hv : V.val i = 0)
    (Q : Phys .periodic L) :
    let T := adjacentNumbers i U.val V.val
    wordCoeff U V (flip .periodic i * Q) = (-1 : ℂ) ^ T.card *
      atomCoeffs Q (update (clearBits U.val T) i 1) (clearBits V.val T) := by
  intro T
  have sub : T ⊆ commonSites U V := fun _ hj =>
    mem_commonSites.mpr (mem_adjacentNumbers.mp hj).2
  have zero (s : Finset (Fin L)) (_ : s ⊆ commonSites U V) (miss : ¬ T ⊆ s) :
      (flip .periodic i * Q) (eraseSites U s) (eraseSites V s) = 0 := by
    apply blocked_entry hl
    intro free
    apply miss
    intro j hj
    obtain ⟨neighbor, hj, _⟩ := mem_adjacentNumbers.mp hj
    have empty : (eraseSites U s).val j = 0 := neighbor.elim
      (fun e => e.symm ▸ free.1) (fun e => e.symm ▸ free.2)
    by_contra notIn
    rw [eraseSites_apply, ite_eq_right notIn] at empty
    omega
  have no {j} (adj : j = i - 1 ∨ j = i + 1) :
      j ∉ commonSites (eraseSites U T) (eraseSites V T) := by
    rw [clear_common]
    intro h
    obtain ⟨both, out⟩ := Finset.mem_sdiff.mp h
    exact out (mem_adjacentNumbers.mpr ⟨adj, mem_commonSites.mp both⟩)
  change partialWordCoeff (commonSites U V) U V _ = _
  rw [forced_sites sub U V _ zero, ← clear_common]
  have site : i ∉ T := by simp [T, hu]
  exact congrArg ((-1 : ℂ) ^ T.card * ·) (empty_no_numbers hl
    (show (eraseSites U T).val i = 0 by simp [site, hu])
    (show (eraseSites V T).val i = 0 by simp [site, hv])
    ⟨no (Or.inl rfl), no (Or.inr rfl)⟩ Q)

end
end Lean4QIntegrability.Blockade
