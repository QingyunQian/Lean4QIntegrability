module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Physical.Adapters
public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Lean4QIntegrability.Models.AlternatingPXP.TransportedLog
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP
noncomputable section

/-- Positive gate parameters on the unit hyperbola. The zero step is excluded. -/
structure Parameters where
  c : ℝ
  s : {s : ℝ // 0 < c ∧ 0 < s ∧ c ^ 2 - s ^ 2 = 1}

theorem Parameters.c_pos (p : Parameters) : 0 < p.c := p.s.property.1

theorem Parameters.s_pos (p : Parameters) : 0 < (p.s : ℝ) := p.s.property.2.1

theorem Parameters.hyperbola (p : Parameters) :
    p.c ^ 2 - (p.s : ℝ) ^ 2 = 1 := p.s.property.2.2

theorem Parameters.one_lt_c (p : Parameters) : 1 < p.c := by
  nlinarith [p.hyperbola, p.c_pos, sq_pos_of_pos p.s_pos]

def step (p : Parameters) : ℝ := Real.log (p.c + (p.s : ℝ))

theorem step_pos (p : Parameters) : 0 < step p :=
  Real.log_pos (p.one_lt_c.trans (lt_add_of_pos_right _ p.s_pos))

/-- The even half step precedes the odd half step in the matrix product.
Both layers act directly on the legal basis. -/
def hamiltonian (p : Parameters) (L : ℕ) : Blockade.Phys .periodic L :=
  MatrixPath.transportedLog (Blockade.evenFlips L) (Blockade.oddFlips L)
    (step p) (step_pos p).le

/-- The site labels start at zero. Even length makes each sublattice consistent
across the closing bond. -/
def family (p : Parameters) : BlockadeFamily .periodic where
  sizes := {L | 6 ≤ L ∧ Even L}
  positive := fun _ h => lt_of_lt_of_le (by decide : 0 < 6) h.1
  hamiltonian := fun L _ => hamiltonian p L

def periodic : Model (PhysicalChainFamily .periodic) where
  Param := Parameters
  family := fun p => (family p).toPhysical

end
end Lean4QIntegrability.AlternatingPXP
