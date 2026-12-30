module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRow
public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Cyclic covariance of the transfer and local insertions
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section

def turn {m : ℕ} (i : Fin (m + 1)) := finRotate (m + 1) ^ i.val

def relabel {m : ℕ} (i : Fin (m + 1)) : Endo (m + 1) ≃ₐ[ℂ] Endo (m + 1) :=
  (Matrix.reindexAlgEquiv ℂ ℂ ((turn i).symm.arrowCongr (Equiv.refl Site))).symm

theorem relabel_apply {m : ℕ} (i : Fin (m + 1)) (M : Endo (m + 1)) (s t : Config (m + 1)) :
    relabel i M s t = M (s ∘ turn i) (t ∘ turn i) := rfl

private theorem trace_rotate {N} (F : Fin (N + 1) → Aux) :
    (List.ofFn (F ∘ finRotate (N + 1))).prod.trace = (List.ofFn F).prod.trace := by
  have rotated : List.ofFn (F ∘ finRotate (N + 1)) = List.ofFn (Fin.tail F) ++ [F 0] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp
    rfl
  rw [rotated, List.prod_append, List.prod_singleton, List.ofFn_succ (f := F), List.prod_cons]
  exact Matrix.trace_mul_comm _ _


theorem trace_turn {m : ℕ} (F : Fin (m + 1) → Aux) (k : ℕ) :
    (List.ofFn (F ∘ (finRotate _ ^ k))).prod.trace = (List.ofFn F).prod.trace := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    exact (trace_rotate (F ∘ (finRotate _ ^ k))).trans ih

theorem relabel_all (P : Gate) {m : ℕ} (i : Fin (m + 1)) (k : ℕ) :
    relabel i (inserted P P m k) = inserted P P m k := by
  ext s t
  simp only [relabel_apply, inserted, mono_all]
  exact congrArg (fun p : Poly => p.coeff k)
    (trace_turn (fun j => vertex P (s j) (t j)) i.val)

private theorem rotate_zero_to {N} (cut : Fin (N + 1)) :
    (finRotate (N + 1) ^ cut.val) 0 = cut := by
  obtain ⟨k, hk⟩ := cut
  apply Fin.ext
  change ((finRotate (N + 1) ^ k) 0).val = k
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev := ih (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate_of_ne_last, prev]
    exact fun e => by have h := congrArg Fin.val e; rw [prev, Fin.val_last] at h; omega


private theorem rotate_offset {N} (k d : ℕ) (s : Fin (N + 1)) :
    (finRotate _ ^ k) (Chain.offset s d) = Chain.offset ((finRotate _ ^ k) s) d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, finRotate_apply,
      finRotate_apply, offset_eq_add, offset_eq_add]
    abel


theorem turn_add {m : ℕ} (j i : Fin (m + 1)) : turn j i = j + i := by
  have e := rotate_offset j.val i.val (0 : Fin (m + 1))
  have oi : Chain.offset (0 : Fin (m + 1)) i.val = i := by
    ext
    rw [Chain.offset_val, Fin.val_zero, zero_add, Nat.mod_eq_of_lt i.isLt]
  rw [rotate_zero_to, oi, offset_eq_add] at e
  exact e.trans (congrArg (j + ·) (Fin.ext (Nat.mod_eq_of_lt i.isLt)))

theorem sum_turn {m : ℕ} {X : Type} [AddCommMonoid X] (i : Fin (m + 1)) (f : Fin (m + 1) → X) :
    ∑ j, f (turn j i) = ∑ j, f j := by
  simp only [turn_add]
  exact Equiv.sum_comp (Equiv.addRight i) f

private theorem recover_embed {m N} (j : Fin (N + 1)) (e : Fin m ↪ Fin (N + 1))
    (B : Op Site (Fin m)) :
    relabel j (Op.embed e B) = Op.embed (e.trans (turn j).toEmbedding) B := by
  let r := turn j
  ext s t
  change Op.embed e B (s ∘ r) (t ∘ r) = _
  rw [Op.embed_apply, Op.embed_apply]
  have same : (∀ i, (∀ a, e a ≠ i) → s (r i) = t (r i)) ↔
      (∀ i, (∀ a, r (e a) ≠ i) → s i = t i) := by
    constructor
    · intro h i hi
      simpa only [Equiv.apply_symm_apply] using h (r.symm i)
        (fun a ha => hi a ((congrArg r ha).trans (r.apply_symm_apply i)))
    · intro h i hi
      exact h (r i) (fun a ha => hi a (r.injective ha))
  simp only [Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, same]
  rfl


theorem relabel_window {m N : ℕ} (j s : Fin (N + 1)) (room : m ≤ N + 1) (B : Endo m) :
    relabel j (Op.embed (Chain.shift s room) B) =
      Op.embed (Chain.shift (turn j s) room) B := by
  rw [recover_embed]
  congr 1
  ext i
  exact congrArg Fin.val (rotate_offset j.val i.val s)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
