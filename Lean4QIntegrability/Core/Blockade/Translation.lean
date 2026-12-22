module

public import Lean4QIntegrability.Core.Blockade.GuardedDensity

namespace Lean4QIntegrability

variable {L : ℕ}

/-- On an even ring the one-site shift also takes the odd layer to the even layer. -/
public theorem Blockade.translation_oddFlips [NeZero L] (h : Even L) :
    translation L * oddFlips L = evenFlips L * translation L := by
  have e := (translation_pxp (L := L)).eq
  rw [← evenFlips_add_oddFlips, mul_add, add_mul, translation_evenFlips h,
    add_comm (evenFlips L * translation L)] at e
  exact add_left_cancel e

/-- Compression of the full right translation agrees with the permutation of
legal basis words used by the blockade flip identities. -/
public theorem BlockadeFamily.toPhysical_translation (H : BlockadeFamily .periodic)
    (L : ℕ) (hL : L ∈ H.sizes) :
    H.toPhysical.translation L hL =
      @Blockade.translation L ⟨(H.positive L hL).ne'⟩ := by
  let : NeZero L := ⟨(H.positive L hL).ne'⟩
  change H.toPhysical.compress L hL (Chain.translation 2 (H.positive L hL)) =
    Blockade.translation L
  rw [H.toPhysical_compress]
  ext x y
  simp only [Blockade.compress_apply, Blockade.translation, Chain.translation,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  have e : Chain.shiftWord 2 L x.val = y.val ↔ Blockade.shiftWord L x = y :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [e]

end Lean4QIntegrability
