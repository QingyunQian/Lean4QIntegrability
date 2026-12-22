module

public import Lean4QIntegrability.Core.Lattice.Family
public import Lean4QIntegrability.Core.Locality.Basic
public import Lean4QIntegrability.Core.Locality.InteractionRange

@[expose] public section

namespace Lean4QIntegrability

/-- Ordinary locality uses arbitrary operators on intervals allowed by the boundary. -/
def Chain.locality (B : Type*) [DecidableEq B] (b : Boundary) (L : ℕ) :
    Locality (Op B (Fin L)) where
  space := Chain.rangeLE B b L
  mono _ _ h := Chain.rangeLE_mono h

@[simp] theorem Chain.locality_space (B : Type*) [DecidableEq B] (b : Boundary) (L k : ℕ) :
    (Chain.locality B b L).space k = Chain.rangeLE B b L k := rfl

namespace ChainFamily

variable {b : Boundary} (H : ChainFamily b)

/-- The test used by `Locality.EventualRange` on an ordinary chain. -/
def withinRange (L : ℕ) (hL : L ∈ H.sizes) (r : ℕ) : Prop :=
  H.hamiltonian L hL ∈ Chain.rangeLE (Fin H.dim) b L r

theorem withinRange_mono (L : ℕ) (hL : L ∈ H.sizes) : Monotone (H.withinRange L hL) :=
  (Chain.locality (Fin H.dim) b L).mem_mono _

end ChainFamily
end Lean4QIntegrability
