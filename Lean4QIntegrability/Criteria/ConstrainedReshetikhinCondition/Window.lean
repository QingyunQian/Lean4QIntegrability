module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Four
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section
open Blockade

namespace Window

/-- Four consecutive slots in the seven-site support of a commutator. -/
def place (d : Fin 4) : Fin 4 ↪ Fin 7 where
  toFun i := ⟨d.val + i.val, by omega⟩
  inj' := fun i k e => by
    have h := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel h)

def atSlot (q : Density 4) (d : Fin 4) : Density 7 := Op.embed (place d) q

def tail (q : Density 4) : Density 7 := atSlot q 1 + atSlot q 2 + atSlot q 3

def bracket (q : Density 4) : Density 7 := ⁅atSlot q 0, tail q⁆

variable {L : ℕ}

private theorem atSlot_embed (h : 7 ≤ L) (j : Fin L) (q : Density 4) (d : Fin 4) :
    Op.embed (Chain.shift j h) (atSlot q d) =
      Op.embed (Chain.shift (Chain.offset j d.val) (show 4 ≤ L by omega)) q := by
  rw [atSlot, Op.embed_embed]
  congr 1
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  simp only [Function.Embedding.trans_apply, Chain.shift_apply, Chain.offset_val,
    Nat.mod_add_mod, Nat.add_assoc]
  rfl

theorem commutatorSum_eq (h : 7 ≤ L) (q : Density 4) :
    commutatorSum (show 4 ≤ L by omega) q = densitySum h (bracket q) := by
  simp only [commutatorSum, densitySum, Chain.translationSum, Boundary.starts]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_three]
  simp only [bracket, tail, Ring.lie_def, Op.embed_sub, Op.embed_mul, Op.embed_add,
    atSlot_embed, Fin.val_zero, offset_zero]
  rfl

/-- The restriction of a single excitation to the seven-site window. -/
def point (i : Fin 7) : Bits 7 := fun u => if i = u then 1 else 0

private theorem tail_ne {q : Density 4} {x y : Bits 7} (h : tail q x y ≠ 0) :
    ∃ d, atSlot q d x y ≠ 0 := by
  by_contra! hn
  simp [tail, hn] at h

private theorem path {A B : Density 7} {x y : Bits 7} (he : ⁅A, B⁆ x y ≠ 0) :
    ∃ z, (A x z ≠ 0 ∧ B z y ≠ 0) ∨ (A z y ≠ 0 ∧ B x z ≠ 0) := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib] at he
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨z, by grind⟩

private theorem slot_agree {q : Density 4} (hq : q ∈ densitySpace 4)
    {d : Fin 4} {x y : Bits 7} (hne : atSlot q d x y ≠ 0)
    (i : Fin 7) (h₁ : i.val ≠ d.val + 1) (h₂ : i.val ≠ d.val + 2) : x i = y i :=
  support_four hq (place d) hne i (fun he => h₁ (congrArg Fin.val he.symm))
    (fun he => h₂ (congrArg Fin.val he.symm))

private theorem bracket_changes {q : Density 4} (hq : q ∈ densitySpace 4)
    {x y : Bits 7} (hne : bracket q x y ≠ 0) :
    ∃ d : Fin 4, ∀ i : Fin 7, x i ≠ y i →
      i.val = 1 ∨ i.val = 2 ∨ i.val = d.val + 1 ∨ i.val = d.val + 2 := by
  obtain ⟨z, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ := path hne
  all_goals
    obtain ⟨d, hd⟩ := tail_ne hb
    refine ⟨d, fun i hi => ?_⟩
    by_contra! hn
    have h₀ := slot_agree hq ha i hn.1 hn.2.1
    have h₁ := slot_agree hq hd i hn.2.2.1 hn.2.2.2
    exact hi (by first | exact h₀.trans h₁ | exact h₁.trans h₀)

/-- Only the two windows with the output at position 1 or 2 survive.
The second ordering covers the wrap in an eight-site ring. -/
theorem possible {q : Density 4} (hq : q ∈ densitySpace 4) {i k : Fin 7}
    (hrel : k.val = i.val + 2 ∨ i.val = 6 ∧ k.val = 0)
    (hne : bracket q (point i) (point k) ≠ 0) : (i = 1 ∧ k = 3) ∨ (i = 2 ∧ k = 4) := by
  obtain ⟨d, hd⟩ := bracket_changes hq hne
  have hik : i ≠ k := by omega
  have hi := hd i (by simp [point, hik.symm])
  have hk := hd k (by simp [point, hik])
  omega

end Window

end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
