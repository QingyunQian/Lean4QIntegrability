module

public import Lean4QIntegrability.Core.Blockade.BlockCount

/-! # Embedding a fixed-boundary segment in a periodic blockade chain

Keeping both endpoint bits and the entire exterior fixed, embed each
legal interior word as a single legal ring configuration. The embedding
intertwines every interior flip with its action on that segment. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L m : ℕ}

/-- Interior configurations with prescribed left and right neighbour bits. -/
abbrev BridgeBasis (m : ℕ) (a z : Fin 2) := {w : Bits m // LegalBridge a z w}

/-- The flip on the interior, compressed to the allowed boundary sector. -/
def bridgeFlip (a z : Fin 2) (j : Fin m) :
    Matrix (BridgeBasis m a z) (BridgeBasis m a z) ℂ :=
  (fullFlip j).submatrix Subtype.val Subtype.val

theorem bridgeFlip_hermitian (a z : Fin 2) (j : Fin m) : (bridgeFlip a z j).IsHermitian := by
  have h : (fullFlip j).IsHermitian := by
    rw [Matrix.IsHermitian, fullFlip, Op.embed_conjTranspose]
    have x : singleX.conjTranspose = singleX := by
      ext u v
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (u 0) (v 0))
        (Pauli.matrix_isHermitian .X).eq
    rw [x]
  exact h.submatrix Subtype.val

/-- The fixed boundary sector selected by a reference configuration. -/
abbrev BlockBasis (i : Fin L) (m : ℕ) (x : Basis .periodic L) :=
  BridgeBasis m (x.val i) (x.val (Chain.offset i (m + 1)))

/-- Extract the column label of the original legal configuration. -/
def originalBridge (i : Fin L) (m : ℕ) (x : Basis .periodic L) : BlockBasis i m x :=
  ⟨blockInterior i m x.val, blockLabel_legal i m x⟩

/-- Replace only the interior, keeping the two endpoints and all other bits. -/
def extendBridge (h : m + 2 ≤ L) (i : Fin L) (x : Basis .periodic L)
    (w : BlockBasis i m x) : Basis .periodic L :=
  (exists_blockExtension h i x w.val w.property).choose

variable (h : m + 2 ≤ L) (i : Fin L) (x : Basis .periodic L)

theorem extendBridge_inside (w : BlockBasis i m x) (j : Fin m) :
    (extendBridge h i x w).val (Chain.offset i (j.val + 1)) = w.val j :=
  congrFun (exists_blockExtension h i x w.val w.property).choose_spec.1 j

theorem extendBridge_outside (w : BlockBasis i m x) (k : Fin L)
    (out : ∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k) :
    (extendBridge h i x w).val k = x.val k :=
  (exists_blockExtension h i x w.val w.property).choose_spec.2 k out

theorem extendBridge_injective : Function.Injective (extendBridge h i x) := by
  intro u v eq
  apply Subtype.ext
  funext j
  rw [← extendBridge_inside h i x u j, eq, extendBridge_inside]

@[simp] theorem extendBridge_original :
    extendBridge h i x (originalBridge i m x) = x := by
  apply Subtype.ext
  funext k
  by_cases out : ∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k
  · exact extendBridge_outside h i x _ k out
  push Not at out
  obtain ⟨j, rfl⟩ := out
  rw [extendBridge_inside]
  rfl

/-- The column for a segment word is the basis vector of its extension. -/
def bridgeInclusion : Matrix (Basis .periodic L) (BlockBasis i m x) ℂ :=
  (1 : Phys .periodic L).submatrix id (extendBridge h i x)

theorem bridgeInclusion_apply (y : Basis .periodic L) (w : BlockBasis i m x) :
    bridgeInclusion h i x y w = if y = extendBridge h i x w then 1 else 0 := by
  simp [bridgeInclusion, Matrix.one_apply]

theorem bridgeInclusion_original (y : Basis .periodic L) :
    bridgeInclusion h i x y (originalBridge i m x) = if y = x then 1 else 0 := by
  rw [bridgeInclusion_apply, extendBridge_original]

theorem bridgeInclusion_isometry :
    (bridgeInclusion h i x).conjTranspose * bridgeInclusion h i x = 1 := by
  ext u v
  simp [Matrix.mul_apply, bridgeInclusion_apply, Matrix.one_apply,
    (extendBridge_injective h i x).eq_iff, eq_comm]

include h in
private theorem inner_inj : Function.Injective (fun j : Fin m => Chain.offset i (j.val + 1)) := by
  intro j k same
  have e : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = ⟨k.val + 1, by omega⟩ :=
    (Chain.shift i h).injective same
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))

/-- The image consists precisely of the configurations agreeing with
the reference configuration off the interior. -/
theorem extendBridge_range (y : Basis .periodic L) :
    (∃ w, y = extendBridge h i x w) ↔
      ∀ k : Fin L, (∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k) → y.val k = x.val k := by
  constructor
  · rintro ⟨w, rfl⟩
    exact extendBridge_outside h i x w
  intro same
  have left : y.val i = x.val i := by
    apply same
    intro j eq
    have zero : Chain.offset i 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    have e : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ :=
      (Chain.shift i h).injective (eq.trans zero.symm)
    have v : j.val + 1 = 0 := congrArg Fin.val e
    omega
  have right : y.val (Chain.offset i (m + 1)) = x.val (Chain.offset i (m + 1)) := by
    apply same
    intro j eq
    have e : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
      (Chain.shift i h).injective eq
    have v : j.val + 1 = m + 1 := congrArg Fin.val e
    omega
  have ok : LegalBridge (y.val i) (y.val (Chain.offset i (m + 1))) (blockInterior i m y.val) :=
    blockLabel_legal i m y
  rw [left, right] at ok
  refine ⟨⟨_, ok⟩, ?_⟩
  apply Subtype.ext
  funext k
  by_cases out : ∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k
  · exact (same k out).trans (extendBridge_outside h i x _ k out).symm
  push Not at out
  obtain ⟨j, rfl⟩ := out
  rw [extendBridge_inside]
  rfl

private theorem flip_entry_bridge (j : Fin m) (u v : BlockBasis i m x) :
    flip .periodic (Chain.offset i (j.val + 1)) (extendBridge h i x u) (extendBridge h i x v) =
      bridgeFlip (x.val i) (x.val (Chain.offset i (m + 1))) j u v := by
  rw [flip_entry, bridgeFlip, Matrix.submatrix_apply, fullFlip_entry]
  simp only [ChangesAt, extendBridge_inside]
  congr 1
  apply propext
  refine and_congr ?_ Iff.rfl
  constructor
  · intro agree k ne
    have e := agree (Chain.offset i (k.val + 1)) (fun same => ne (inner_inj h i same))
    rwa [extendBridge_inside, extendBridge_inside] at e
  intro agree k ne
  by_cases out : ∀ t : Fin m, Chain.offset i (t.val + 1) ≠ k
  · rw [extendBridge_outside h i x u k out, extendBridge_outside h i x v k out]
  push Not at out
  obtain ⟨t, rfl⟩ := out
  rw [extendBridge_inside, extendBridge_inside]
  exact agree t (by rintro rfl; exact ne rfl)

/-- Every interior flip acts within the fixed exterior sector and agrees
there with the corresponding fixed-endpoint flip. -/
theorem flip_bridgeInclusion (j : Fin m) :
    flip .periodic (Chain.offset i (j.val + 1)) * bridgeInclusion h i x =
      bridgeInclusion h i x * bridgeFlip (x.val i) (x.val (Chain.offset i (m + 1))) j := by
  ext y v
  have lhs (A : Phys .periodic L) : (A * bridgeInclusion h i x) y v =
      A y (extendBridge h i x v) := by
    simp [Matrix.mul_apply, bridgeInclusion_apply]
  rw [lhs, Matrix.mul_apply]
  by_cases inside : ∃ w, y = extendBridge h i x w
  · obtain ⟨w, rfl⟩ := inside
    simp [bridgeInclusion_apply, (extendBridge_injective h i x).eq_iff, flip_entry_bridge]
  have no : ¬ChangesAt (Chain.offset i (j.val + 1)) y (extendBridge h i x v) := by
    intro e
    apply inside
    rw [extendBridge_range]
    intro k out
    exact (e.1 k (out j)).trans (extendBridge_outside h i x v k out)
  simp [flip_entry, no, bridgeInclusion_apply, not_exists.mp inside]

/-- Read off any matrix element of intertwined operators in this sector. -/
theorem bridgeInclusion_entry {A : Phys .periodic L}
    {B : Matrix (BlockBasis i m x) (BlockBasis i m x) ℂ}
    (eq : A * bridgeInclusion h i x = bridgeInclusion h i x * B) (u v : BlockBasis i m x) :
    A (extendBridge h i x u) (extendBridge h i x v) = B u v := by
  have e := congrArg (fun T => T (extendBridge h i x u) v) eq
  simpa [Matrix.mul_apply, bridgeInclusion_apply, (extendBridge_injective h i x).eq_iff] using e

/-- The diagonal element of a ring operator at the reference state
equals the local diagonal element at the extracted interior word. -/
theorem bridgeInclusion_diagonal {A : Phys .periodic L}
    {B : Matrix (BlockBasis i m x) (BlockBasis i m x) ℂ}
    (eq : A * bridgeInclusion h i x = bridgeInclusion h i x * B) :
    A x x = B (originalBridge i m x) (originalBridge i m x) := by
  simpa only [extendBridge_original] using
    bridgeInclusion_entry h i x eq (originalBridge i m x) (originalBridge i m x)

end
end Lean4QIntegrability.Blockade
