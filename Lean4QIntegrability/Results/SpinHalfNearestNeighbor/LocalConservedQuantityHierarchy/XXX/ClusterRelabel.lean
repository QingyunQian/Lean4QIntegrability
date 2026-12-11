module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterSupport
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.RestrictedRotation
import Lean4QIntegrability.Knowledge.Pauli.Window

/-! Returning from rotated coordinates sends each embedded window to the
same ordered window starting at the corresponding original site. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

private theorem recover_embed {m N} (r : Equiv.Perm (Fin N)) (e : Fin m ↪ Fin N)
    (B : Op Spin (Fin m)) :
    (siteRelabel r).symm (Op.embed e B) = Op.embed (e.trans r.toEmbedding) B := by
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

private theorem rotate_offset {N} (k d : ℕ) (s : Fin (N + 1)) :
    (finRotate _ ^ k) (Chain.offset s d) = Chain.offset ((finRotate _ ^ k) s) d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, finRotate_apply,
      finRotate_apply, offset_eq_add, offset_eq_add]
    abel

/-- An embedded operator in rotated coordinates is the same local operator in
the original coordinates, with only the window start translated. -/
public theorem recover_rotate_window {m N} (k : ℕ) (s : Fin (N + 1)) (room : m ≤ N + 1)
    (B : Op Spin (Fin m)) :
    (siteRelabel (finRotate _ ^ k)).symm (Op.embed (Chain.shift s room) B) =
      Op.embed (Chain.shift ((finRotate _ ^ k) s) room) B := by
  rw [recover_embed]
  congr 1
  ext i
  exact congrArg Fin.val (rotate_offset k i.val s)

private theorem recover_range {N m} (r : Equiv.Perm (Fin N))
    (slide : ∀ s d, r (Chain.offset s d) = Chain.offset (r s) d) {Q : Op Spin (Fin N)}
    (localQ : Q ∈ Chain.rangeLE Spin .periodic N m) :
    (siteRelabel r).symm Q ∈ Chain.rangeLE Spin .periodic N m := by
  induction localQ using Submodule.span_induction with
  | mem M mem =>
    rcases mem with rfl | ⟨l, hl, bound, s, _, B, rfl⟩
    · rw [map_one]
      exact Chain.one_mem_rangeLE
    · have comm : (Chain.shift s hl).trans r.toEmbedding = Chain.shift (r s) hl := by
        ext i; exact congrArg Fin.val (slide s i.val)
      rw [recover_embed, comm]
      exact Chain.embed_shift_mem_rangeLE hl bound (Finset.mem_univ _) _
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha

/-- Returning to the original labels preserves the range of any periodic operator. -/
public theorem recover_rotate_range {N m} (k : ℕ) {Q : Op Spin (Fin (N + 1))}
    (localQ : Q ∈ Chain.rangeLE Spin .periodic (N + 1) m) :
    (siteRelabel (finRotate _ ^ k)).symm Q ∈ Chain.rangeLE Spin .periodic (N + 1) m :=
  recover_range _ (fun s d => rotate_offset k d s) localQ

/-- The periodic range filtration is invariant under every cyclic relabeling. -/
public theorem siteRelabel_mem_rangeLE_iff {N m} (k : ℕ) (Q : Op Spin (Fin (N + 1))) :
    siteRelabel (finRotate _ ^ k) Q ∈ Chain.rangeLE Spin .periodic (N + 1) m ↔
      Q ∈ Chain.rangeLE Spin .periodic (N + 1) m := by
  let r := finRotate (N + 1) ^ k
  constructor
  · intro h
    simpa only [AlgEquiv.symm_apply_apply] using recover_rotate_range k h
  · intro h
    have shiftBack (s : Fin (N + 1)) (d : ℕ) :
        r.symm (Chain.offset s d) = Chain.offset (r.symm s) d := by
      apply r.injective
      rw [Equiv.apply_symm_apply, show r (Chain.offset (r.symm s) d) =
        Chain.offset (r (r.symm s)) d from rotate_offset k d _, Equiv.apply_symm_apply]
    exact recover_range r.symm shiftBack h

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
