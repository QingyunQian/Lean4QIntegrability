module

public import Lean4QIntegrability.Core.Matrix.DoubleVector
public import Lean4QIntegrability.Core.Quasilocal.SectionTransfer

/-! # Common sections for a Hermitian dilation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)]

/-- Common sections in the two components, chosen independently. -/
def doubleSections (S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))) :
    Submodule ℂ (∀ i, EuclideanSpace ℂ (m i ⊕ m i)) where
  carrier := {x | (fun i => fstVec (x i)) ∈ S ∧ (fun i => sndVec (x i)) ∈ S}
  zero_mem' := ⟨S.zero_mem, S.zero_mem⟩
  add_mem' := fun a b => ⟨S.add_mem a.1 b.1, S.add_mem a.2 b.2⟩
  smul_mem' := fun z _ a => ⟨S.smul_mem z a.1, S.smul_mem z a.2⟩

/-- Relate both components at the same radius. -/
def doubleRelation (R : SectionRelation (fun i => EuclideanSpace ℂ (m i))) :
    SectionRelation (fun i => EuclideanSpace ℂ (m i ⊕ m i)) :=
  fun r i j => {
    carrier := {p | (fstVec p.1, fstVec p.2) ∈ R r i j ∧
      (sndVec p.1, sndVec p.2) ∈ R r i j}
    zero_mem' := ⟨(R r i j).zero_mem, (R r i j).zero_mem⟩
    add_mem' := fun a b => ⟨(R r i j).add_mem a.1 b.1, (R r i j).add_mem a.2 b.2⟩
    smul_mem' := fun z _ a => ⟨(R r i j).smul_mem z a.1, (R r i j).smul_mem z a.2⟩ }

/-- Both components have the prescribed local support. -/
def doubleLocal (U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop) (r : ℕ) (i : I)
    (v : EuclideanSpace ℂ (m i ⊕ m i)) : Prop :=
  U r i (fstVec v) ∧ U r i (sndVec v)

theorem approximable_double_iff (l : Filter I) (S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i)))
    (x : ∀ i, EuclideanSpace ℂ (m i ⊕ m i)) :
    Approximable l (doubleSections S) x ↔
      Approximable l S (fun i => fstVec (x i)) ∧ Approximable l S (fun i => sndVec (x i)) := by
  constructor
  · intro h
    constructor
    · intro ε hε
      obtain ⟨y, hy, near⟩ := h ε hε
      refine ⟨fun i => fstVec (y i), hy.1, ?_⟩
      filter_upwards [near] with i hi
      exact (norm_fstVec_le (x i - y i)).trans_lt hi
    · intro ε hε
      obtain ⟨y, hy, near⟩ := h ε hε
      refine ⟨fun i => sndVec (y i), hy.2, ?_⟩
      filter_upwards [near] with i hi
      exact (norm_sndVec_le (x i - y i)).trans_lt hi
  · rintro ⟨a, b⟩ ε hε
    obtain ⟨y, hy, ey⟩ := a (ε / 2) (half_pos hε)
    obtain ⟨z, hz, ez⟩ := b (ε / 2) (half_pos hε)
    refine ⟨fun i => pairVec (y i) (z i), ⟨hy, hz⟩, ?_⟩
    filter_upwards [ey, ez] with i hi hj
    have bound := norm_pairVec_le (fstVec (x i) - y i) (sndVec (x i) - z i)
    have eq : pairVec (fstVec (x i) - y i) (sndVec (x i) - z i) =
        x i - pairVec (y i) (z i) := by
      ext k
      cases k <;> rfl
    rw [eq] at bound
    exact bound.trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

variable {l : Filter I} {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {R : SectionRelation (fun i => EuclideanSpace ℂ (m i))}
  {U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop}

/-- Different coherence radii in the two components can be enlarged to
one common radius using the eventual monotonicity of the relation. -/
theorem sectionTransfer_double (tr : SectionTransfer l S R) :
    SectionTransfer l (doubleSections S) (doubleRelation R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r s hrs
    filter_upwards [tr.mono r s hrs] with i hi
    filter_upwards [hi] with j hj
    intro v hv
    exact ⟨hj hv.1, hj hv.2⟩
  · intro r
    filter_upwards [tr.compare r] with i hi
    filter_upwards [hi] with j hj v w h
    have a := pow_le_pow_left₀ (norm_nonneg _) (hj _ _ h.1) 2
    have b := pow_le_pow_left₀ (norm_nonneg _) (hj _ _ h.2) 2
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sq_double w, mul_pow, norm_sq_double v, mul_add]
    simpa only [mul_pow] using add_le_add a b
  · intro x
    change ((fun i => fstVec (x i)) ∈ S ∧ (fun i => sndVec (x i)) ∈ S) ↔ _
    rw [tr.mem_iff, tr.mem_iff]
    constructor
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      refine ⟨max r s, ?_⟩
      filter_upwards [hr, hs, tr.mono _ _ (le_max_left r s), tr.mono _ _ (le_max_right r s)]
        with i hi ki mi ni
      filter_upwards [hi, ki, mi, ni] with j hj kj mj nj
      exact ⟨mj hj, nj kj⟩
    · rintro ⟨r, h⟩
      exact ⟨⟨r, h.mono fun _ hi => hi.mono fun _ hj => hj.1⟩,
        ⟨r, h.mono fun _ hi => hi.mono fun _ hj => hj.2⟩⟩

theorem hasLocalLifts_double (lifts : HasLocalLifts l S R U) :
    HasLocalLifts l (doubleSections S) (doubleRelation R) (doubleLocal U) := by
  intro r
  filter_upwards [lifts r] with i hi v hv
  obtain ⟨a, ha, ea⟩ := hi _ hv.1
  obtain ⟨b, hb, eb⟩ := hi _ hv.2
  refine ⟨fun j => pairVec (a j) (b j), ⟨ha, hb⟩, ?_⟩
  filter_upwards [ea, eb] with j hj kj
  exact ⟨hj, kj⟩

variable [∀ i, DecidableEq (m i)]

/-- Transfer a Hermitian dilation. The upper off-diagonal block acts on
the second component, the adjoint on the first component. -/
theorem preservesSections_double (tr : SectionTransfer l S R) (T : ∀ i, Matrix (m i) (m i) ℂ)
    (h : PreservesSections l R (fun i v => toEuclideanCLM (n := m i) (𝕜 := ℂ) (T i) v))
    (ha : PreservesSections l R (fun i v => toEuclideanCLM (n := m i) (𝕜 := ℂ) (T i)ᴴ v)) :
    PreservesSections l (doubleRelation R) (fun i v =>
      toEuclideanCLM (n := m i ⊕ m i) (𝕜 := ℂ) (double (T i)) v) := by
  intro r
  obtain ⟨s, hs⟩ := h r
  obtain ⟨t, ht⟩ := ha r
  refine ⟨max s t, ?_⟩
  filter_upwards [hs, ht, tr.mono _ _ (le_max_left s t), tr.mono _ _ (le_max_right s t)]
    with i hi ki mi ni
  filter_upwards [hi, ki, mi, ni] with j hj kj mj nj v w e
  constructor
  · simp only [fstVec_double_apply]
    exact mj (hj _ _ e.2)
  · simp only [sndVec_double_apply]
    exact nj (kj _ _ e.1)

end
end Lean4QIntegrability.MatrixPath
