module

public import Lean4QIntegrability.Core.Blockade.WordBasis
import Lean4QIntegrability.Core.Lattice.Tensor

/-! # Reading local range from the word coefficients -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

variable {b : Boundary} {L m k : ℕ} {U V : Basis b L} {A : Phys b L}

theorem word_eq_one_of_support_eq_empty (empty : wordSupport U V = ∅) : word U V = 1 := by
  have zero (i : Fin L) : U.val i = 0 ∧ V.val i = 0 := by
    have no : i ∉ wordSupport U V := by simp [empty]
    rw [mem_wordSupport] at no
    omega
  ext x y
  rw [word_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h
    apply Subtype.ext
    funext i
    rcases h i with h | h
    · exact h.2.2
    · exact h.1.symm.trans (((zero i).1.trans (zero i).2.symm).trans h.2)
  · rintro rfl i
    exact Or.inl ⟨(zero i).1, (zero i).2, rfl⟩

/-- Restrict the tensor to any set of sites covering its support. -/
theorem word_eq_embed (e : Fin m ↪ Fin L) (cover : ∀ i ∈ wordSupport U V, ∃ a, e a = i) :
    word U V = compress b L
      (Op.embed e (Op.tensor fun a => wordLetter (U.val (e a)) (V.val (e a)))) := by
  rw [Op.embed_tensor, word, atom]
  apply congrArg (compress b L)
  apply congrArg Op.tensor
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hi
    rw [e.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hi]
    have no : i ∉ wordSupport U V := fun active => hi (cover i active)
    rw [mem_wordSupport] at no
    rw [show U.val i = 0 by omega, show V.val i = 0 by omega, wordLetter_zero]

theorem word_mem_localSpace (cover : Covered b k (wordSupport U V)) :
    word U V ∈ localSpace b L k := by
  rcases cover with empty | ⟨m, h, bound, j, start, all⟩
  · rw [word_eq_one_of_support_eq_empty empty]
    exact one_mem_localSpace
  · exact ⟨_, Chain.embed_shift_mem_rangeLE h bound start _,
      (word_eq_embed (Chain.shift j h) all).symm⟩

private theorem unused_embed (e : Fin m ↪ Fin L) (D : Op (Fin 2) (Fin m)) {i : Fin L}
    (outside : ∀ a, e a ≠ i) (x y : Basis b L) :
    compress b L (Op.embed e D) x y =
      if x.val i = y.val i then
        compress b L (Op.embed e D) (eraseSites x {i}) (eraseSites y {i}) else 0 := by
  simp only [compress_apply, Op.embed_apply]
  by_cases eq : x.val i = y.val i
  · have restrict (z : Basis b L) : (eraseSites z {i}).val ∘ e = z.val ∘ e := by
      funext a
      simp [outside a]
    have off :
        (∀ j, (∀ a, e a ≠ j) → x.val j = y.val j) ↔
        ∀ j, (∀ a, e a ≠ j) → (eraseSites x {i}).val j = (eraseSites y {i}).val j := by
      apply forall_congr'
      intro j
      by_cases hj : j = i
      · subst j
        simp [eq]
      · simp [hj]
    rw [ite_eq_left eq, restrict, restrict]
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact (h₂ (off.mp h₁)).elim
    · exact (h₁ (off.mpr h₃)).elim
    · rfl
  · rw [ite_eq_right eq, ite_eq_right (fun h => eq (h i outside))]

/-- The coefficient of an embedded block can only use sites in that block. -/
theorem wordSupport_subset_of_embed (e : Fin m ↪ Fin L) (D : Op (Fin 2) (Fin m))
    (nz : wordCoeff U V (compress b L (Op.embed e D)) ≠ 0) :
    ∀ i ∈ wordSupport U V, ∃ a, e a = i := by
  intro i hi
  by_contra outside
  exact nz (wordCoeff_eq_zero_of_unused hi (unused_embed e D (not_exists.mp outside)))

theorem wordCoeff_eq_zero_of_not_covered (locality : A ∈ localSpace b L k)
    (outside : ¬ Covered b k (wordSupport U V)) : wordCoeff U V A = 0 := by
  have sub : localSpace b L k ≤ LinearMap.ker (wordCoeff U V) := by
    rw [localSpace, Chain.rangeLE, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨R, (one | ⟨m, h, bound, j, start, D, rfl⟩), rfl⟩
    · rw [Set.mem_singleton_iff.mp one, compress_one]
      let z : Basis b L := ⟨fun _ => 0, fun _ _ => Or.inl rfl⟩
      have empty : wordSupport z z = ∅ := by ext i; simp [z]
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← word_eq_one_of_support_eq_empty empty,
        wordCoeff_word, ite_eq_right]
      intro eq
      obtain ⟨hu, hv⟩ := Prod.mk.inj eq
      exact outside (Or.inl (by rw [hu, hv]; exact empty))
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_contra nz
      exact outside (Or.inr ⟨m, h, bound, j, start, wordSupport_subset_of_embed _ D nz⟩)
  exact sub locality

theorem covered_of_wordCoeff_ne_zero (locality : A ∈ localSpace b L k)
    (nz : wordCoeff U V A ≠ 0) : Covered b k (wordSupport U V) :=
  by_contradiction fun outside => nz (wordCoeff_eq_zero_of_not_covered locality outside)

/-- Exact range test by the support of every nonzero coefficient. -/
theorem mem_localSpace_iff_wordCoeff :
    A ∈ localSpace b L k ↔
      ∀ U V : Basis b L, wordCoeff U V A ≠ 0 → Covered b k (wordSupport U V) := by
  refine ⟨fun locality _ _ nz => covered_of_wordCoeff_ne_zero locality nz, ?_⟩
  intro h
  rw [← sum_wordCoeff_word A]
  apply Submodule.sum_mem
  rintro ⟨U, V⟩ _
  by_cases nz : wordCoeff U V A = 0
  · simp [nz]
  · exact Submodule.smul_mem _ _ (word_mem_localSpace (h U V nz))

theorem word_mem_localSpace_iff :
    word U V ∈ localSpace b L k ↔ Covered b k (wordSupport U V) := by
  refine ⟨fun h => covered_of_wordCoeff_ne_zero h ?_, word_mem_localSpace⟩
  simp

theorem mem_localSpace_iff_atomCoeff :
    A ∈ localSpace b L k ↔
      ∀ u v : Bits L, atomCoeff b u v A ≠ 0 → Covered b k (occupiedSites u ∪ occupiedSites v) := by
  rw [mem_localSpace_iff_wordCoeff]
  constructor
  · intro h u v nz
    by_cases hu : Legal b u
    · by_cases hv : Legal b v
      · rw [atomCoeff_of_legal hu hv] at nz
        exact h ⟨u, hu⟩ ⟨v, hv⟩ nz
      · exact (nz (by rw [atomCoeff_eq_zero_of_not_legal_right u hv]; rfl)).elim
    · exact (nz (by rw [atomCoeff_eq_zero_of_not_legal_left hu v]; rfl)).elim
  · intro h U V nz
    exact h U.val V.val (by rw [atomCoeff_of_legal U.property V.property]; exact nz)

end Lean4QIntegrability.Blockade
