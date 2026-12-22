module

public import Lean4QIntegrability.Core.Blockade.SectionCommutator
public import Mathlib.Data.ZMod.Basic

/-! # Integer displacements of the origin on even rings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Filter

variable {L : ℕ}

/-- Reduce a signed displacement modulo the circumference of a nonempty ring. -/
def signedSite (d : ℤ) (h : 0 < L) : Fin L :=
  ⟨(d : ZMod L).val, by
    let : NeZero L := ⟨h.ne'⟩
    exact ZMod.val_lt _⟩

theorem signedSite_nat (d : ℕ) (h : d < L) :
    signedSite (d : ℤ) (show 0 < L by omega) = ⟨d, h⟩ := by
  apply Fin.ext
  change ((d : ℤ) : ZMod L).val = d
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt h]

theorem signedSite_neg (d : ℕ) (pos : 0 < d) (h : d < L) :
    signedSite (-(d : ℤ)) (by omega : 0 < L) = Chain.offset ⟨0, by omega⟩ (L - d) := by
  let : NeZero L := ⟨by omega⟩
  have nz : (d : ZMod L) ≠ 0 := by
    intro eq
    have := ZMod.val_natCast_of_lt h
    rw [eq, ZMod.val_zero] at this
    omega
  apply Fin.ext
  change (↑(-(d : ℤ)) : ZMod L).val = _
  rw [Int.cast_neg, Int.cast_natCast, ZMod.neg_val, ite_eq_right nz, ZMod.val_natCast_of_lt h,
    Chain.offset_val, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- A fixed signed displacement, extended by zero at the empty ring. -/
def signedFlip (d : ℤ) (L : ℕ) : Phys .periodic L :=
  if h : 0 < L then flip .periodic (signedSite d h) else 0

theorem signedFlip_apply (d : ℤ) (h : 0 < L) :
    signedFlip d L = flip .periodic (signedSite d h) := by
  rw [signedFlip, dite_eq_left h]

theorem mem_bridgeSections_signedFlip (d : ℤ) :
    (fun L => hsVector (signedFlip d L)) ∈ bridgeSections := by
  cases d with
  | ofNat n =>
    apply mem_bridgeSections_flip_right n
    filter_upwards [eventually_room n] with L h
    have big : n < L := by omega
    exact ⟨big, (signedFlip_apply n (by omega : 0 < L)).trans
      (congrArg (flip .periodic) (signedSite_nat n big))⟩
  | negSucc n =>
    apply mem_bridgeSections_flip_left (n + 1)
    filter_upwards [eventually_room (n + 1)] with L h
    have big : 0 < L := by omega
    refine ⟨big, ?_⟩
    change signedFlip (-((n + 1 : ℕ) : ℤ)) L = _
    rw [signedFlip_apply _ big, signedSite_neg _ (by omega) (by omega)]

end
end Lean4QIntegrability.Blockade
