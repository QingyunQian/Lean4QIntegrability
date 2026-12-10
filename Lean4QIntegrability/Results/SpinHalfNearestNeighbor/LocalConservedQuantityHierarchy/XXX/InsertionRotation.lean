module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MarkedProduct

/-! Rotating a marked ring cyclically permutes the factors of its auxiliary trace.
The normalized row can therefore be read at any unmarked vertex. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "ssnoc" => Fin.snoc (α := fun _ => Spin)

/-- The chosen vertex weight after fixing the physical row and column spin. -/
private def markedVertex (mark : Bool) (s t : Spin) : Aux := fun a b =>
  if mark then (if s = t ∧ b = a then 1 else 0)
  else (if a = t ∧ b = s then 1 else 0)

private theorem marked_product_entry {N} (marks : Fin N → Bool)
    (s t : Fin N → Spin) (a b : Spin) :
    (List.ofFn fun i => markedVertex (marks i) (s i) (t i)).prod a b =
      if insertionSweep marks a s = ssnoc t b then 1 else 0 := by
  induction N generalizing a with
  | zero =>
    have eq : (fun _ : Fin 1 => a) = ssnoc t b ↔ a = b := by
      constructor
      · intro h
        exact congrFun h (Fin.last 0)
      · rintro rfl
        funext i; fin_cases i; rfl
    simp [insertionSweep, Matrix.one_apply, eq]
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have split : ssnoc t b = scons (t 0) (ssnoc (Fin.tail t) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    have step (d : Spin) := ih (Fin.tail marks) (Fin.tail s) (Fin.tail t) d
    simp only [Fin.tail] at step
    simp_rw [step]
    cases mark : marks 0 with
    | false =>
      by_cases h : a = t 0 <;> simp only [insertionSweep, mark, Bool.false_eq_true, ite_false,
        markedVertex, split, Fin.cons_inj, h, false_and, true_and, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
    | true =>
      by_cases h : s 0 = t 0 <;> simp only [insertionSweep, mark, ite_true, markedVertex,
        split, Fin.cons_inj, h, false_and, true_and, ite_false, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero]

private theorem insertionTransfer_trace {N} (marks : Fin N → Bool) (s t : Fin N → Spin) :
    insertionTransfer marks s t =
      (List.ofFn fun i => markedVertex (marks i) (s i) (t i)).prod.trace := by
  simp only [insertionTransfer, Matrix.trace, Matrix.diag_apply, marked_product_entry]

private theorem trace_rotate {N} (F : Fin (N + 1) → Aux) :
    (List.ofFn (F ∘ finRotate (N + 1))).prod.trace = (List.ofFn F).prod.trace := by
  have rotated : List.ofFn (F ∘ finRotate (N + 1)) = List.ofFn (Fin.tail F) ++ [F 0] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp
    rfl
  rw [rotated, List.prod_append, List.prod_singleton, List.ofFn_succ (f := F), List.prod_cons]
  exact Matrix.trace_mul_comm _ _

private theorem transfer_rotate {N} (marks : Fin (N + 1) → Bool) (s t : Fin (N + 1) → Spin) :
    insertionTransfer (marks ∘ finRotate _) (s ∘ finRotate _) (t ∘ finRotate _) =
      insertionTransfer marks s t := by
  simp only [insertionTransfer_trace]
  exact trace_rotate (fun i => markedVertex (marks i) (s i) (t i))

private theorem permutation_entry {N} (e : Equiv.Perm (Fin N)) (s t : Fin N → Spin) :
    sitePermutation e s t = (if s ∘ e = t then 1 else 0 : ℂ) := by
  simp [sitePermutation, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.arrowCongr]

private theorem normalize_entry {N} (marks : Fin (N + 1) → Bool) (s t : Fin (N + 1) → Spin) :
    normalizedInsertion marks s t = insertionTransfer marks s (t ∘ (finRotate _).symm) := by
  rw [normalizedInsertion, transfer_zero_inv _ (by omega), Matrix.mul_apply]
  let r := finRotate (N + 1)
  have cond (v : Fin (N + 1) → Spin) : v ∘ r = t ↔ v = t ∘ r.symm := by
    constructor
    · intro eq
      rw [← eq, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    · rintro rfl
      simp [Function.comp_assoc]
  change (∑ v, insertionTransfer marks s v * sitePermutation r v t) = _
  simp [permutation_entry, cond, mul_ite, r]

private theorem normalized_rotate_one {N} (marks : Fin (N + 1) → Bool) (s t : Fin (N + 1) → Spin) :
    normalizedInsertion (marks ∘ finRotate _) (s ∘ finRotate _) (t ∘ finRotate _) =
      normalizedInsertion marks s t := by
  rw [normalize_entry, normalize_entry]
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Equiv.symm_comp_self,
    Function.comp_id] using transfer_rotate marks s (t ∘ (finRotate _).symm)

/-- Rotating the marks and both physical configurations by the same number of
sites preserves the normalized insertion matrix element. -/
public theorem normalizedInsertion_rotate {N} (marks : Fin (N + 1) → Bool)
    (s t : Fin (N + 1) → Spin) (k : ℕ) :
    normalizedInsertion (marks ∘ (finRotate _ ^ k)) (s ∘ (finRotate _ ^ k)) (t ∘ (finRotate _ ^ k)) =
      normalizedInsertion marks s t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    exact (normalized_rotate_one (marks ∘ (finRotate _ ^ k)) (s ∘ (finRotate _ ^ k))
      (t ∘ (finRotate _ ^ k))).trans ih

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

/-- At any unmarked site, the operator is the ordered physical swap permutation
at that cut, transported back to the original site labels. -/
public theorem normalizedInsertion_at_cut {N} (marks : Fin (N + 1) → Bool)
    (cut : Fin (N + 1)) (unmarked : marks cut = false) :
    let r := finRotate (N + 1) ^ cut.val
    normalizedInsertion marks =
      sitePermutation (r * insertionPermutation (Fin.tail (marks ∘ r)) * r⁻¹) := by
  let r := finRotate (N + 1) ^ cut.val
  let ms := Fin.tail (marks ∘ r)
  have cutForm : marks ∘ r = Fin.cons false ms := by
    rw [← Fin.cons_self_tail (marks ∘ r)]
    congr 1
    change marks ((finRotate _ ^ cut.val) 0) = false
    rwa [rotate_zero_to]
  ext s t
  rw [← normalizedInsertion_rotate marks s t cut.val]
  change normalizedInsertion (marks ∘ r) (s ∘ r) (t ∘ r) = _
  rw [cutForm, normalizedInsertion_eq_permutation, permutation_entry, permutation_entry]
  have same : (s ∘ r) ∘ insertionPermutation ms = t ∘ r ↔
      s ∘ (r * insertionPermutation ms * r⁻¹) = t := by
    constructor
    · intro eq
      exact funext fun i => by simpa [Function.comp_apply, Equiv.Perm.mul_apply] using congrFun eq (r.symm i)
    · intro eq
      exact funext fun i => by simpa [Function.comp_apply, Equiv.Perm.mul_apply] using congrFun eq (r i)
  simp only [Fin.tail_cons, same]
  rfl

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
