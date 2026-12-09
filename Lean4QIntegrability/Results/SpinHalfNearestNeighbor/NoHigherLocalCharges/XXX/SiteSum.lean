module

public import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! The sum of one on-site matrix over all sites, and the operators that commute with it.

Write `S_ι(A) = ∑_{i ∈ ι} A_i` for an on-site matrix `A`. Nothing here depends on the model.

* An on-site matrix on a block of sites is the same matrix on the ring: `embed e (A_a) = A_{e a}`
  (`embed_site`). A single site has range one (`site_mem_rangeLE_one`).
* If an operator `C` on the sites `κ` commutes with `S_κ(A)`, then `C` placed on any sites of a
  larger system commutes with `S_ι(A)` (`commute_siteSum_embed`): the sites of `C` contribute
  the embedded `S_κ(A)`, and every other site is disjoint from `C`.
* If a bond density `h` commutes with `A ⊗ 1 + 1 ⊗ A`, then so do `h₁₂` and `h₂₃` on three sites
  with `S_3(A)`, hence also `[h₁₂, h₂₃]`, and therefore `∑_j [h_j, h_{j+1}]` commutes with
  `S_N(A)` on every ring of at least three sites (`commute_siteSum_translationSum_lie`). -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX

open ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint)

section Sites

variable {B ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq B]

/-- An on-site matrix at site `a` of a block is the same matrix at the image of `a`. -/
theorem embed_site [DecidableEq κ] (e : κ ↪ ι) (A : Matrix B B ℂ) (a : κ) :
    Op.embed e (Op.site A a) = Op.site A (e a) := by
  ext s t
  simp only [Op.embed_apply, Op.site, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      have same := agrees i fun c h => hi ⟨c, h⟩
      have ne : i ≠ e a := fun h => hi ⟨a, h.symm⟩
      rw [Function.update_of_ne ne, same, Matrix.one_apply_eq]
    · intro c
      by_cases h : c = a
      · subst h
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h, Function.update_of_ne (e.injective.ne h)]
  · push Not at agrees
    obtain ⟨i, off, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Function.update_of_ne fun h => off a h.symm, Matrix.one_apply_ne different]

variable [Fintype B]

/-- An on-site matrix commutes with every operator that does not act on its site. -/
theorem commute_site_embed (e : κ ↪ ι) (A : Matrix B B ℂ) (C : Op B κ) {i : ι}
    (away : ∀ a, e a ≠ i) : Commute (Op.site A i) (Op.embed e C) := by
  have single : Op.site A i =
      Op.embed (Function.Embedding.punit i : Unit ↪ ι) (Op.site A ()) :=
    (embed_site (Function.Embedding.punit i : Unit ↪ ι) A ()).symm
  rw [single]
  exact commute_embed_of_disjoint _ _ (fun _ a h => away a h.symm) _ _

/-- An operator that commutes with the sum of `A` over its own sites still commutes with the
sum of `A` over all sites after it is placed in a larger system. -/
theorem commute_siteSum_embed [DecidableEq κ] (e : κ ↪ ι) (A : Matrix B B ℂ) {C : Op B κ}
    (commute : Commute (∑ a, Op.site A a) C) :
    Commute (∑ i, Op.site A i) (Op.embed e C) := by
  have inside : Commute (∑ i ∈ Finset.univ.map e, Op.site A i) (Op.embed e C) := by
    rw [Finset.sum_map]
    simp only [← embed_site, ← Op.embed_sum]
    change _ * _ = _ * _
    rw [← Op.embed_mul, ← Op.embed_mul, commute.eq]
  have outside : Commute (∑ i ∈ (Finset.univ.map e)ᶜ, Op.site A i) (Op.embed e C) := by
    refine Commute.sum_left _ _ _ fun i hi => commute_site_embed e A C fun a h => ?_
    exact Finset.mem_compl.mp hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, h⟩)
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e)]
  exact inside.add_left outside

end Sites

section Ring

variable {d N : ℕ}

/-- An on-site matrix has range one. -/
theorem site_mem_rangeLE_one (bc : Boundary) (A : Matrix (Fin d) (Fin d) ℂ) (j : Fin N) :
    Op.site A j ∈ Chain.rangeLE (Fin d) bc N 1 := by
  have start : j ∈ bc.starts N 1 := by cases bc <;> simp [Boundary.starts]
  have single : Op.site A j = Op.embed (Chain.shift j j.pos) (Op.site A 0) := by
    rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]
  rw [single]
  exact Chain.embed_shift_mem_rangeLE j.pos le_rfl start _

/-- If a bond density `h` commutes with `A ⊗ 1 + 1 ⊗ A`, then `∑_j [h_j, h_{j+1}]` commutes
with the sum of `A` over all sites of a ring of at least three sites. -/
theorem commute_siteSum_translationSum_lie (h₃ : 3 ≤ N) (A : Matrix (Fin d) (Fin d) ℂ)
    {h : Op (Fin d) (Fin 2)} (commute : Commute (∑ a, Op.site A a) h) :
    Commute (∑ j : Fin N, Op.site A j)
      (Chain.translationSum .periodic h₃ ⁅leftBond h, rightBond h⁆) := by
  have left : Commute (∑ a : Fin 3, Op.site A a) (leftBond h) :=
    commute_siteSum_embed _ A commute
  have right : Commute (∑ a : Fin 3, Op.site A a) (rightBond h) :=
    commute_siteSum_embed _ A commute
  have both : Commute (∑ a : Fin 3, Op.site A a) ⁅leftBond h, rightBond h⁆ := by
    rw [Ring.lie_def]
    exact (left.mul_right right).sub_right (right.mul_right left)
  exact Commute.sum_right _ _ _ fun j _ => commute_siteSum_embed _ A both

end Ring

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
