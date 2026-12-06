module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Lean4QIntegrability

/-- Operators on the sites `ι`, each with on-site basis `B`, as matrices in the product
basis. A basis state assigns one element of `B` to every site. -/
abbrev Op (B ι : Type*) := Matrix (ι → B) (ι → B) ℂ

namespace Op

variable {B ι κ : Type*}

/-- The tensor product of one single-site matrix per site. -/
def tensor [Fintype ι] (w : ι → Matrix B B ℂ) : Op B ι :=
  Matrix.of fun s t => ∏ i, w i (s i) (t i)

@[simp] theorem tensor_apply [Fintype ι] (w : ι → Matrix B B ℂ) (s t : ι → B) :
    tensor w s t = ∏ i, w i (s i) (t i) := rfl

theorem tensor_conjTranspose [Fintype ι] (w : ι → Matrix B B ℂ) :
    (tensor w).conjTranspose = tensor fun i => (w i).conjTranspose := by
  ext s t
  simp [Matrix.conjTranspose_apply, star_prod]

/-- Tensor products multiply site by site. -/
theorem tensor_mul [Fintype ι] [DecidableEq ι] [Fintype B] (w v : ι → Matrix B B ℂ) :
    tensor w * tensor v = tensor fun i => w i * v i := by
  ext s t
  simp only [Matrix.mul_apply, tensor_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i u => w i (s i) u * v i u (t i)).symm

/-- The on-site matrix `A` at site `i`, with the identity at every other site. -/
def site [Fintype ι] [DecidableEq ι] [DecidableEq B] (A : Matrix B B ℂ) (i : ι) : Op B ι :=
  tensor (Function.update (fun _ => 1) i A)

/-- Two basis states are equal when they agree on the image of `e` and outside it. -/
private theorem eq_of_agree (e : κ → ι) {s t : ι → B}
    (off : ∀ i, (∀ a, e a ≠ i) → s i = t i) (on : s ∘ e = t ∘ e) : s = t := by
  funext i
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    exact congrFun on a
  · exact off i (not_exists.mp hi)

section Embed

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq B]

/-- Act by `A` on the sites in the image of `e` and by the identity on every other site.
Factor `a` of `A` acts at site `e a`, so the order of the sites is the one given by `e`. -/
def embed (e : κ ↪ ι) (A : Op B κ) : Op B ι :=
  Matrix.of fun s t => if ∀ i, (∀ a, e a ≠ i) → s i = t i then A (s ∘ e) (t ∘ e) else 0

theorem embed_apply (e : κ ↪ ι) (A : Op B κ) (s t : ι → B) :
    embed e A s t = if ∀ i, (∀ a, e a ≠ i) → s i = t i then A (s ∘ e) (t ∘ e) else 0 := rfl

theorem embed_add (e : κ ↪ ι) (A C : Op B κ) : embed e (A + C) = embed e A + embed e C := by
  ext s t
  simp only [embed_apply, Matrix.add_apply]
  split <;> simp

theorem embed_smul (e : κ ↪ ι) (c : ℂ) (A : Op B κ) : embed e (c • A) = c • embed e A := by
  ext s t
  simp only [embed_apply, Matrix.smul_apply]
  split <;> simp

/-- `embed` as a linear map, which supplies its compatibility with sums and differences. -/
def embedLinear (e : κ ↪ ι) : Op B κ →ₗ[ℂ] Op B ι where
  toFun := embed e
  map_add' := embed_add e
  map_smul' := embed_smul e

@[simp] theorem embedLinear_apply (e : κ ↪ ι) (A : Op B κ) : embedLinear e A = embed e A := rfl

@[simp] theorem embed_zero (e : κ ↪ ι) : embed e (0 : Op B κ) = 0 :=
  map_zero (embedLinear e)

theorem embed_neg (e : κ ↪ ι) (A : Op B κ) : embed e (-A) = -embed e A :=
  map_neg (embedLinear e) A

theorem embed_sub (e : κ ↪ ι) (A C : Op B κ) : embed e (A - C) = embed e A - embed e C :=
  map_sub (embedLinear e) A C

theorem embed_sum {α : Type*} (e : κ ↪ ι) (S : Finset α) (f : α → Op B κ) :
    embed e (∑ x ∈ S, f x) = ∑ x ∈ S, embed e (f x) :=
  map_sum (embedLinear e) f S

theorem embed_conjTranspose (e : κ ↪ ι) (A : Op B κ) :
    (embed e A).conjTranspose = embed e A.conjTranspose := by
  ext s t
  have swap : (∀ i, (∀ a, e a ≠ i) → t i = s i) ↔ ∀ i, (∀ a, e a ≠ i) → s i = t i := by
    simp only [eq_comm]
  simp only [Matrix.conjTranspose_apply, embed_apply, swap]
  split <;> simp

@[simp] theorem embed_one (e : κ ↪ ι) : embed e (1 : Op B κ) = 1 := by
  ext s t
  rw [embed_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp
  · simp only [h, ite_false]
    split_ifs with off on
    · exact (h (eq_of_agree e off on)).elim
    · rfl
    · rfl

/-- `embed` respects products: operators on the same sites multiply there. -/
theorem embed_mul [Fintype B] [DecidableEq κ] (e : κ ↪ ι) (A C : Op B κ) :
    embed e (A * C) = embed e A * embed e C := by
  classical
  ext s t
  rw [Matrix.mul_apply, embed_apply]
  by_cases off : ∀ i, (∀ a, e a ≠ i) → s i = t i
  · rw [ite_eq_left off, Matrix.mul_apply]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun u : ι → B => ∀ i, (∀ a, e a ≠ i) → s i = u i)]
    · refine Finset.sum_nbij' (fun u => u ∘ e) (fun v => Function.extend e v s)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
      · intro v _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hi a ha)]
      · intro u hu
        have agree := (Finset.mem_filter.mp hu).2
        funext i
        by_cases hi : ∃ a, e a = i
        · obtain ⟨a, rfl⟩ := hi
          exact e.injective.extend_apply _ _ a
        · rw [Function.extend_apply' _ _ _ hi]
          exact agree i (not_exists.mp hi)
      · intro v _
        funext a
        exact e.injective.extend_apply _ _ a
      · intro u hu
        have agree := (Finset.mem_filter.mp hu).2
        have rest : ∀ i, (∀ a, e a ≠ i) → u i = t i :=
          fun i hi => (agree i hi).symm.trans (off i hi)
        rw [embed_apply, embed_apply, ite_eq_left agree, ite_eq_left rest]
    · intro u _ hne
      by_contra hn
      exact hne (by rw [embed_apply, ite_eq_right hn, zero_mul])
  · rw [ite_eq_right off]
    symm
    apply Finset.sum_eq_zero
    intro u _
    rw [embed_apply, embed_apply]
    split_ifs with h₁ h₂
    · exact (off fun i hi => (h₁ i hi).trans (h₂ i hi)).elim
    all_goals simp

/-- Embedding in two steps is embedding along the composite. -/
theorem embed_embed {μ : Type*} [Fintype μ] [DecidableEq μ] (e : κ ↪ ι) (f : ι ↪ μ)
    (A : Op B κ) : embed f (embed e A) = embed (e.trans f) A := by
  ext s t
  simp only [embed_apply, Function.Embedding.trans_apply]
  have split : (∀ i, (∀ a, f (e a) ≠ i) → s i = t i) ↔
      (∀ i, (∀ a, f a ≠ i) → s i = t i) ∧
        ∀ j, (∀ a, e a ≠ j) → (s ∘ f) j = (t ∘ f) j := by
    constructor
    · intro h
      refine ⟨fun i hi => h i fun a => hi (e a), fun j hj => h (f j) fun a ha => ?_⟩
      exact hj a (f.injective ha)
    · rintro ⟨outer, inner⟩ i hi
      by_cases hf : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := hf
        exact inner j fun a ha => hi a (congrArg f ha)
      · exact outer i (not_exists.mp hf)
  by_cases outer : ∀ i, (∀ a, f a ≠ i) → s i = t i
  · by_cases inner : ∀ j, (∀ a, e a ≠ j) → (s ∘ f) j = (t ∘ f) j
    · rw [ite_eq_left outer, ite_eq_left inner, ite_eq_left (split.mpr ⟨outer, inner⟩)]
      rfl
    · rw [ite_eq_left outer, ite_eq_right inner, ite_eq_right fun h => inner (split.mp h).2]
  · rw [ite_eq_right outer, ite_eq_right fun h => outer (split.mp h).1]

end Embed

end Op

end Lean4QIntegrability
