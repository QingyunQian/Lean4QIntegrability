module

public import Lean4QIntegrability.Core.Blockade.BridgeNorm
public import Mathlib.Algebra.Star.Subalgebra

/-! # Nested fixed-endpoint regions on blockade rings

Adding a guard on each side of an arbitrary density amounts to restricting
its matrix to the legal interior words for each new endpoint pair.
Applied to a bridge density, this gives the inclusion of smaller regions. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L m : ℕ}

/-- Restrict an arbitrary density to each legal sector. -/
def bridgeRestrict (A : Op (Fin 2) (Fin m)) : BridgeOperator m :=
  fun _ _ => A.submatrix Subtype.val Subtype.val

private theorem offset_add_one (i : Fin L) (n : ℕ) :
    Chain.offset (Chain.offset i 1) n = Chain.offset i (n + 1) := by
  apply Fin.ext
  simp only [Chain.offset_val, Nat.mod_add_mod, Nat.add_right_comm i.val 1 n, Nat.add_assoc]

/-- Compression of an arbitrary density is a fixed-endpoint region on
the interval enlarged by one site on either side. -/
theorem bridgeRegion_restrict (h : m + 2 ≤ L) (i : Fin L) (A : Op (Fin 2) (Fin m)) :
    bridgeRegion h i (bridgeRestrict A) =
      compress .periodic L (Op.embed (Chain.shift (Chain.offset i 1) (by omega : m ≤ L)) A) := by
  ext x y
  rw [bridgeRegion_apply, compress_apply, Op.embed_apply]
  simp only [Chain.shift_apply, offset_add_one]
  by_cases off : ∀ k, (∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k) → x.val k = y.val k
  · rw [ite_eq_left off, ite_eq_left off]
    obtain ⟨-, left, right⟩ := (bridgeExterior_iff h i _ _).mpr off
    have legal : LegalBridge (x.val i) (x.val (Chain.offset i (m + 1)))
        (blockInterior i m y.val) := by
      rw [left, right]
      exact blockLabel_legal i m y
    have inner (x : Bits L) :
        x ∘ Chain.shift (Chain.offset i 1) (by omega : m ≤ L) = blockInterior i m x := by
      funext j
      simp only [Function.comp_apply, Chain.shift_apply, offset_add_one, blockInterior]
    rw [bridgeEntry, dite_eq_left ⟨blockLabel_legal i m x, legal⟩, inner, inner]
    rfl
  rw [ite_eq_right off, ite_eq_right off]

/-- Enlarging a local region by one site on each side changes its
sector representation and leaves the physical operator unchanged. -/
def bridgeExtend (D : BridgeOperator m) : BridgeOperator (m + 2) := bridgeRestrict (bridgeDensity D)

theorem bridgeRegion_extend (h : m + 2 + 2 ≤ L) (i : Fin L) (D : BridgeOperator m) :
    bridgeRegion h i (bridgeExtend D) =
      bridgeRegion (by omega : m + 2 ≤ L) (Chain.offset i 1) D :=
  bridgeRegion_restrict h i (bridgeDensity D)

/-- The physical algebra of a segment with its two endpoint bits fixed. -/
def bridgeAlgebra (h : m + 2 ≤ L) (i : Fin L) : StarSubalgebra ℂ (Phys .periodic L) :=
  (bridgeRegionHom h i).range

theorem mem_bridgeAlgebra_iff (h : m + 2 ≤ L) (i : Fin L) (Q : Phys .periodic L) :
    Q ∈ bridgeAlgebra h i ↔ ∃ D : BridgeOperator m, bridgeRegion h i D = Q := Iff.rfl

theorem bridgeAlgebra_local (h : m + 2 ≤ L) (i : Fin L) {Q : Phys .periodic L}
    (hq : Q ∈ bridgeAlgebra h i) : Q ∈ localSpace .periodic L (m + 2) := by
  obtain ⟨D, rfl⟩ := (mem_bridgeAlgebra_iff h i _).mp hq
  exact bridgeRegion_local h i D

/-- Inclusion holds even when the enlarged region fills the entire ring. -/
theorem bridgeAlgebra_mono (h : m + 2 + 2 ≤ L) (i : Fin L) :
    bridgeAlgebra (by omega : m + 2 ≤ L) (Chain.offset i 1) ≤ bridgeAlgebra h i := by
  rintro Q ⟨D, rfl⟩
  exact ⟨bridgeExtend D, bridgeRegion_extend h i D⟩

open scoped Matrix.Norms.L2Operator

/-- The sector extension preserves the maximum operator norm. -/
theorem bridgeExtend_norm (D : BridgeOperator m) :
    ‖bridgeExtend D‖ = ‖D‖ := by
  let i : Fin (m + 5) := 0
  have h : m + 2 + 2 ≤ m + 5 := by omega
  rw [← bridgeRegion_norm h i (bridgeExtend D) (by omega), bridgeRegion_extend,
    bridgeRegion_norm _ _ _ (by omega)]

/-- The abstract inclusion is a unital star homomorphism. Check its
identities in an auxiliary ring with one spare exterior site, where
both physical realizations are faithful. -/
def bridgeExtendHom (m : ℕ) : BridgeOperator m →⋆ₐ[ℂ] BridgeOperator (m + 2) := by
  let i : Fin (m + 5) := 0
  have h : m + 2 + 2 ≤ m + 5 := by omega
  have inj := bridgeRegion_injective h i (by omega)
  exact {
    toFun := bridgeExtend
    map_zero' := inj (by rw [bridgeRegion_extend, bridgeRegion_zero, bridgeRegion_zero])
    map_one' := inj (by rw [bridgeRegion_extend, bridgeRegion_one, bridgeRegion_one])
    map_add' := fun D E => inj (by
      rw [bridgeRegion_extend, bridgeRegion_add, bridgeRegion_add,
        bridgeRegion_extend, bridgeRegion_extend])
    map_mul' := fun D E => inj (by
      rw [bridgeRegion_extend, bridgeRegion_mul, bridgeRegion_mul,
        bridgeRegion_extend, bridgeRegion_extend])
    commutes' := fun c => inj (by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, bridgeRegion_extend,
        bridgeRegion_smul, bridgeRegion_smul, bridgeRegion_one, bridgeRegion_one])
    map_star' := fun D => inj (by
      rw [bridgeRegion_extend, bridgeRegion_conjTranspose, bridgeRegion_conjTranspose,
        bridgeRegion_extend]) }

@[simp] theorem bridgeExtendHom_apply (D : BridgeOperator m) :
    bridgeExtendHom m D = bridgeExtend D := rfl

theorem bridgeExtend_injective (m : ℕ) : Function.Injective (@bridgeExtend m) := by
  intro D E same
  let i : Fin (m + 5) := 0
  have h : m + 2 + 2 ≤ m + 5 := by omega
  apply bridgeRegion_injective (by omega : m + 2 ≤ m + 5) (Chain.offset i 1) (by omega)
  rw [← bridgeRegion_extend h, ← bridgeRegion_extend h, same]

end
end Lean4QIntegrability.Blockade
