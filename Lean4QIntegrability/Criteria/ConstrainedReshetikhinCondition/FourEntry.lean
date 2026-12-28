module

public import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.FourRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section
open Blockade

namespace Window

private def edit (x : Bits 7) (v : Fin 2 × Fin 2) : Bits 7 := fun i =>
  if i = 1 then v.1 else if i = 2 then v.2 else x i

private theorem sum_edit (x : Bits 7) (f : Bits 7 → ℂ)
    (hf : ∀ z, f z ≠ 0 → ∀ i, i ≠ 1 → i ≠ 2 → z i = x i) :
    ∑ z, f z = ∑ v, f (edit x v) := by
  have hinj : Function.Injective (edit x) := by
    intro a b he
    exact Prod.ext (congrFun he 1) (congrFun he 2)
  symm
  refine Fintype.sum_of_injective _ hinj _ _ ?_ (fun _ => rfl)
  intro z hz
  by_contra hn
  apply hz
  refine ⟨(z 1, z 2), ?_⟩
  funext i
  unfold edit
  split_ifs with h₁ h₂
  · rw [h₁]
  · rw [h₂]
  · exact (hf z hn i h₁ h₂).symm

/-- Each order has just four possible intermediate words. We work with
all bit strings in the window, including those violating the blockade. -/
private theorem expand (q : Density 4) (hq : q ∈ densitySpace 4) (x y : Bits 7) :
    bracket q x y =
      (∑ v, atSlot q 0 x (edit x v) * tail q (edit x v) y) -
      (∑ v, tail q x (edit y v) * atSlot q 0 (edit y v) y) := by
  rw [bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · apply sum_edit
    intro z hz i h₁ h₂
    exact (support_four hq (place 0) (left_ne_zero_of_mul hz) i (Ne.symm h₁) (Ne.symm h₂)).symm
  · apply sum_edit
    intro z hz i h₁ h₂
    exact support_four hq (place 0) (right_ne_zero_of_mul hz) i (Ne.symm h₁) (Ne.symm h₂)

private theorem left (a b c d e f : ℝ) :
    bracket (four a b c d e f) (point 1) (point 3) =
      (f : ℂ) ^ 2 + ((b : ℂ) + e) * (b + 2 * e) - ((b : ℂ) + e) * b := by
  rw [expand _ (four_mem a b c d e f)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tail, Matrix.add_apply, atSlot,
    Op.embed_apply]
  simp [Fin.forall_fin_succ, point, edit, place, four, Fin.prod_univ_four, P, n,
    Pauli.matrix]
  ring

private theorem right (a b c d e f : ℝ) :
    bracket (four a b c d e f) (point 2) (point 4) =
      (e : ℂ) * (b + 2 * e) - ((b : ℂ) + e) * e := by
  rw [expand _ (four_mem a b c d e f)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tail, Matrix.add_apply, atSlot,
    Op.embed_apply]
  simp [Fin.forall_fin_succ, point, edit, place, four, Fin.prod_univ_four, P, n,
    Pauli.matrix]
  ring_nf
  simp

end Window

variable {L : ℕ} [NeZero L]

/-- Two hops via site one, two flips via the vacuum and the reversed
pair of flips via the double excitation give the three terms. -/
theorem four_entry (h : 8 ≤ L) (a b c d e f : ℝ) :
    commutatorSum (show 4 ≤ L by omega) (four a b c d e f)
      (excitation (by omega) 0) (excitation (by omega) 2) =
      (f : ℂ) ^ 2 + ((b : ℂ) + 2 * e) ^ 2 - ((b : ℂ) + e) ^ 2 := by
  rw [Window.two_terms h (four_mem a b c d e f), Window.left, Window.right]
  ring

/-- The third test case, with one arbitrary complex four-site correction. -/
theorem corrected_four_entry (h : 8 ≤ L) (a b c d e f : ℝ)
    (q : Density 4) (hq : q ∈ densitySpace 4) :
    (commutatorSum (show 4 ≤ L by omega) (four a b c d e f) + densitySum (by omega) q :
      Phys .periodic L) (excitation (by omega) 0) (excitation (by omega) 2) =
      (f : ℂ) ^ 2 + ((b : ℂ) + 2 * e) ^ 2 - ((b : ℂ) + e) ^ 2 := by
  rw [Matrix.add_apply, four_entry h, densitySum_four_entry h hq, add_zero]

theorem four_not_inRange (h : 8 ≤ L) (a b c d e f : ℝ)
    (hne : f ^ 2 + (b + 2 * e) ^ 2 - (b + e) ^ 2 ≠ 0) :
    ¬ InRange (show 4 ≤ L by omega)
      (commutatorSum (show 4 ≤ L by omega) (four a b c d e f)) := by
  rintro ⟨q, hq, eq⟩
  have he := densitySum_four_entry h hq
  rw [eq, four_entry h] at he
  exact hne (by exact_mod_cast he)

/-- The nonzero entry is a uniform witness on the entire allowed tail. -/
theorem higher_four (B : BlockadeFamily .periodic) (a b c d e f : ℝ)
    (hne : f ^ 2 + (b + 2 * e) ^ 2 - (b + e) ^ 2 ≠ 0) :
    Higher B 4 (four a b c d e f) := by
  refine ⟨8, by decide, ?_⟩
  intro L _ h
  have : NeZero L := ⟨by omega⟩
  exact four_not_inRange h a b c d e f hne

end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
