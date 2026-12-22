module

public import Lean4QIntegrability.Core.Blockade.Representative
public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Lean4QIntegrability.Core.Physical.Adapters
public import Lean4QIntegrability.Core.Quasilocal.Transfer

@[expose] public section

open Filter Topology

namespace Lean4QIntegrability
noncomputable section

namespace Blockade

variable {L k : ℕ}

def guardInterior (k : ℕ) : Fin k ↪ Fin (k + 2) where
  toFun a := ⟨1 + a.val, by omega⟩
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

/-- Add a neighbouring site at either end and enforce every bond inside the
enlarged interval on the input and output words. This matrix is independent of the ring length. -/
def guardedDensity (M : Op (Fin 2) (Fin k)) : Op (Fin 2) (Fin (k + 2)) :=
  projector .openFree (k + 2) * Op.embed (guardInterior k) M * projector .openFree (k + 2)

private theorem offset_one_add (i : Fin L) (a : ℕ) :
    Chain.offset (Chain.offset i 1) a = Chain.offset i (1 + a) := by
  apply Fin.ext
  rw [Chain.offset_val, Chain.offset_val, Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc]

theorem embed_guardedDensity (i : Fin L) (h : k + 2 ≤ L) (M : Op (Fin 2) (Fin k)) :
    Op.embed (Chain.shift i h) (guardedDensity M) = guardedBlock i h M := by
  have sites : (guardInterior k).trans (Chain.shift i h) =
      Chain.shift (Chain.offset i 1) (by omega : k ≤ L) := by
    ext a
    exact congrArg Fin.val (offset_one_add i a.val).symm
  rw [guardedDensity, Op.embed_mul, Op.embed_mul, Op.embed_embed, sites]
  rfl

/-- Entrywise convergence is preserved because the new entries are fixed
coordinate selections multiplied by fixed diagonal projector entries. -/
theorem tendsto_guardedDensity {α : Type*} {l : Filter α}
    {d : α → Op (Fin 2) (Fin k)} {D : Op (Fin 2) (Fin k)}
    (lim : ∀ x y, Tendsto (fun a => d a x y) l (𝓝 (D x y))) (x y : Bits (k + 2)) :
    Tendsto (fun a => guardedDensity (d a) x y) l (𝓝 (guardedDensity D x y)) := by
  simp only [guardedDensity, projector_eq_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Op.embed_apply]
  by_cases h : ∀ i, (∀ a, guardInterior k a ≠ i) → x i = y i
  · simp only [ite_eq_left h]
    exact (tendsto_const_nhds.mul (lim _ _)).mul tendsto_const_nhds
  · simp only [ite_eq_right h]
    exact tendsto_const_nhds

/-- The full right shift preserves the set of legal periodic words. -/
theorem projector_commute_translation (hL : 0 < L) :
    Commute (projector .periodic L) (Chain.translation 2 hL) := by
  let : NeZero L := ⟨hL.ne'⟩
  let e := Chain.shiftWord 2 L
  have invariant (x : Bits L) : Legal .periodic (e x) ↔ Legal .periodic x := by
    constructor
    · intro h
      have legal : Legal .periodic (e.symm (e x)) := ((shiftWord L).symm ⟨e x, h⟩).property
      rwa [e.symm_apply_apply] at legal
    · exact fun h => (shiftWord L ⟨x, h⟩).property
  change Commute (projector .periodic L) (e.toPEquiv.toMatrix : Op (Fin 2) (Fin L))
  rw [projector_eq_diagonal, commute_iff_eq, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [Matrix.submatrix_apply, id_eq, e.symm_apply_apply, Matrix.diagonal_apply,
    invariant, e.injective.eq_iff]

end Blockade

namespace BlockadeFamily

variable (H : BlockadeFamily .periodic)

theorem toPhysical_shiftInvariant (L : ℕ) (hL : L ∈ H.sizes) :
    H.toPhysical.ShiftInvariant L hL :=
  Blockade.projector_commute_translation (H.positive L hL)

/-- The first layer vanishes. Layer `r + 1` uses the radius-`r` representative
enlarged by one guard site at each end. -/
def guardedDensities (d : H.toPhysical.DensityFamily) : H.toPhysical.DensityFamily
  | 0, _, _ => 0
  | r + 1, L, hL => Blockade.guardedDensity (d r L hL)

theorem guardedDensities_converge {d : H.toPhysical.DensityFamily}
    (h : H.toPhysical.DensityConverges d) :
    H.toPhysical.DensityConverges (H.guardedDensities d) := by
  intro r
  cases r with
  | zero => exact ⟨0, fun _ _ => tendsto_const_nhds⟩
  | succ r =>
    obtain ⟨D, lim⟩ := h r
    exact ⟨Blockade.guardedDensity D, Blockade.tendsto_guardedDensity
      (k := 2 * r + 1) (d := fun L : H.toPhysical.sizes => d r L.val L.property) lim⟩

end BlockadeFamily
end
end Lean4QIntegrability
