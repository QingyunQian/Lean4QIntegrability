module

public import Lean4QIntegrability.Core.Blockade.WordCoeff
public import Lean4QIntegrability.Core.Blockade.Symmetry

/-! # Action of a single flip on blockade word coefficients -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Function

variable {L : ℕ}

/-- A coefficient table, set to zero at illegal pairs of bit strings. -/
def atomCoeffs {b : Boundary} (Q : Phys b L) (u v : Bits L) : ℂ :=
  atomCoeff b u v Q

variable [NeZero L]

/-- Both nearest neighbors are vacant. The center bit is unconstrained. -/
def vacantNeighbors (i : Fin L) (u : Bits L) : Prop :=
  u (i - 1) = 0 ∧ u (i + 1) = 0

instance (i : Fin L) (u : Bits L) : Decidable (vacantNeighbors i u) := by
  unfold vacantNeighbors
  infer_instance

/-- The number letters next to the chosen site. On a two-site ring a
coincident left and right neighbor is counted only once. -/
def adjacentNumbers (i : Fin L) (u v : Bits L) : Finset (Fin L) :=
  ({i - 1, i + 1} : Finset (Fin L)).filter fun j => u j = 1 ∧ v j = 1

@[simp] theorem mem_adjacentNumbers {i j : Fin L} {u v : Bits L} :
    j ∈ adjacentNumbers i u v ↔
      (j = i - 1 ∨ j = i + 1) ∧ u j = 1 ∧ v j = 1 := by
  simp [adjacentNumbers]

/-- Coefficient of the target word (u,v) in the commutator [Fᵢ,Q], given
the coefficients c of Q. The four cases of the target letter are number,
raising, lowering and identity. In the last case all adjacent number
letters must be cleared before inserting the source flip. -/
def flipCoeff (i : Fin L) (c : Bits L → Bits L → ℂ) (u v : Bits L) : ℂ :=
  if u i = 1 then
    if v i = 1 then
      2 * (c (update u i 0) v - c u (update v i 0))
    else
      (if vacantNeighbors i v then 0 else c (update u i 0) v) - c u (update v i 1)
  else
    if v i = 1 then
      c (update u i 1) v - (if vacantNeighbors i u then 0 else c u (update v i 0))
    else
      let S := adjacentNumbers i u v
      let x := clearBits u S
      let y := clearBits v S
      (-1 : ℂ) ^ S.card * (c (update x i 1) y - c x (update y i 1))

end
end Lean4QIntegrability.Blockade
