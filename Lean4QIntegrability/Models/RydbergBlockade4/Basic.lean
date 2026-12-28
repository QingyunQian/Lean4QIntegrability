module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Physical.Adapters
public import Lean4QIntegrability.Core.Spin.Pauli

@[expose] public section

namespace Lean4QIntegrability.RydbergBlockade4
noncomputable section

/-- Flip, spin-dependent flip, occupation, two density interactions and hopping. -/
structure Parameters where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  k : ℝ

/-- The projector `P` onto an empty site. -/
def vacant : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

/-- The occupation number `n`. -/
def occupied : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

/-- Sum each word from its own left endpoint on the ring. The two flip couplings
give `ZPXP` and `PXPZ`, and the hopping word exchanges the middle pair. Shorter
words have identities on the right. Compression follows the full-chain sum. -/
def hamiltonian (p : Parameters) (L : ℕ) (hL : 6 ≤ L) : Blockade.Phys .periodic L :=
  let X := Pauli.matrix .X
  let Y := Pauli.matrix .Y
  let Z := Pauli.matrix .Z
  let density :=
    (p.a : ℂ) • Op.tensor ![vacant, X, vacant, 1]
    + (p.b : ℂ) • Op.tensor ![Z, vacant, X, vacant]
    + (p.b : ℂ) • Op.tensor ![vacant, X, vacant, Z]
    + (p.u : ℂ) • Op.tensor ![occupied, 1, 1, 1]
    + (p.v : ℂ) • Op.tensor ![occupied, 1, occupied, 1]
    + (p.w : ℂ) • Op.tensor ![occupied, 1, 1, occupied]
    + ((p.k : ℂ) / 2) • (Op.tensor ![vacant, X, X, vacant] + Op.tensor ![vacant, Y, Y, vacant])
  Blockade.compress .periodic L (Chain.translationSum .periodic (show 4 ≤ L by omega) density)

/-- The six offsets from −2 through 3 are distinct at every allowed length. -/
def family (p : Parameters) : BlockadeFamily .periodic where
  sizes := {L | 6 ≤ L}
  positive := fun _ h => lt_of_lt_of_le (by decide : 0 < 6) h
  hamiltonian := hamiltonian p

/-- Physical matrix indices are exactly the legal bit strings, including the closing bond. -/
def periodic : Model (PhysicalChainFamily .periodic) where
  Param := Parameters
  family := fun p => (family p).toPhysical

end
end Lean4QIntegrability.RydbergBlockade4
