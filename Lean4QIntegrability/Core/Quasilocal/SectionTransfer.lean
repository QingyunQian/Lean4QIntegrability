module

public import Lean4QIntegrability.Core.Quasilocal.Approximation

/-! # Comparing common sections at two finite lengths -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] {l : Filter ι} {S : Submodule ℂ (∀ i, E i)}

/-- A relation between two fibers, indexed by the allowed radius.
The two entries of a related pair represent the same local datum. -/
abbrev SectionRelation (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] := ℕ → ∀ i j, Submodule ℂ (E i × E j)

/-- A common section admits one finite radius at which all sufficiently
large fibers agree. The thresholds can depend on that radius. -/
def Coherent (l : Filter ι) (R : SectionRelation E) (x : ∀ i, E i) : Prop :=
  ∃ r, ∀ᶠ i in l, ∀ᶠ j in l, (x i, x j) ∈ R r i j

/-- Related pairs at a fixed radius have comparable norms. No uniform
length threshold across all radii is required. -/
structure SectionTransfer (l : Filter ι) (S : Submodule ℂ (∀ i, E i))
    (R : SectionRelation E) : Prop where
  mono : ∀ r s : ℕ, r ≤ s → ∀ᶠ i in l, ∀ᶠ j in l, R r i j ≤ R s i j
  compare : ∀ r, ∀ᶠ i in l, ∀ᶠ j in l, ∀ v w, (v, w) ∈ R r i j → ‖w‖ ≤ 2 * ‖v‖
  mem_iff : ∀ x, x ∈ S ↔ Coherent l R x

/-- A local vector in one sufficiently large fiber can be extended to
a common section. The threshold is chosen before the vector. -/
def HasLocalLifts (l : Filter ι) (S : Submodule ℂ (∀ i, E i)) (R : SectionRelation E)
    (U : ℕ → ∀ i, E i → Prop) : Prop :=
  ∀ r, ∀ᶠ i in l, ∀ v, U r i v → ∃ y ∈ S, ∀ᶠ j in l, (v, y j) ∈ R r i j

/-- A map of local data can enlarge the radius while preserving exact
agreement between sufficiently large fibers. -/
def PreservesSections (l : Filter ι) (R : SectionRelation E)
    (A : ∀ i, E i → E i) : Prop :=
  ∀ r, ∃ s, ∀ᶠ i in l, ∀ᶠ j in l, ∀ v w, (v, w) ∈ R r i j → (A i v, A j w) ∈ R s i j

variable {R : SectionRelation E} {A B : ∀ i, E i → E i} {x : ∀ i, E i}

namespace PreservesSections

theorem id : PreservesSections l R (fun _ v => v) :=
  fun r => ⟨r, Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ h => h⟩

theorem mem (h : PreservesSections l R A) (tr : SectionTransfer l S R) (hx : x ∈ S) :
    (fun i => A i (x i)) ∈ S := by
  obtain ⟨r, hr⟩ := (tr.mem_iff _).mp hx
  obtain ⟨s, hs⟩ := h r
  apply (tr.mem_iff _).mpr
  refine ⟨s, ?_⟩
  filter_upwards [hr, hs] with i hi ai
  filter_upwards [hi, ai] with j hj aj
  exact aj _ _ hj

theorem comp (h : PreservesSections l R A) (k : PreservesSections l R B) :
    PreservesSections l R (fun i v => A i (B i v)) := by
  intro r
  obtain ⟨s, hs⟩ := k r
  obtain ⟨t, ht⟩ := h s
  refine ⟨t, ?_⟩
  filter_upwards [hs, ht] with i hi ai
  filter_upwards [hi, ai] with j hj aj u v e
  exact aj _ _ (hj _ _ e)

theorem smul (h : PreservesSections l R A) (c : ℂ) :
    PreservesSections l R (fun i v => c • A i v) := by
  intro r
  obtain ⟨s, hs⟩ := h r
  refine ⟨s, ?_⟩
  filter_upwards [hs] with i hi
  filter_upwards [hi] with j hj u v e
  exact (R s i j).smul_mem c (hj _ _ e)

theorem add (h : PreservesSections l R A) (k : PreservesSections l R B)
    (tr : SectionTransfer l S R) : PreservesSections l R (fun i v => A i v + B i v) := by
  intro r
  obtain ⟨s, hs⟩ := h r
  obtain ⟨t, ht⟩ := k r
  refine ⟨max s t, ?_⟩
  filter_upwards [hs, ht, tr.mono _ _ (le_max_left s t), tr.mono _ _ (le_max_right s t)]
    with i hi ki mi ni
  filter_upwards [hi, ki, mi, ni] with j hj kj mj nj u v e
  exact (R _ i j).add_mem (mj (hj _ _ e)) (nj (kj _ _ e))

end PreservesSections

end
end Lean4QIntegrability
