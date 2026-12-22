module

public import Lean4QIntegrability.Core.Blockade.Locality
public import Lean4QIntegrability.Core.Lattice.LocalityAdapter

@[expose] public section

namespace Lean4QIntegrability

/-- At every range take the image of ordinary locality under blockade compression. -/
noncomputable def Blockade.locality (b : Boundary) (L : ℕ) : Locality (Blockade.Phys b L) :=
  (Chain.locality (Fin 2) b L).map (Blockade.compress b L)

@[simp] theorem Blockade.locality_space (b : Boundary) (L k : ℕ) :
    (Blockade.locality b L).space k = Blockade.localSpace b L k := rfl

namespace BlockadeFamily

variable {b : Boundary} (H : BlockadeFamily b)

/-- The test used by `Locality.EventualRange` on a blockade chain. -/
def withinRange (L : ℕ) (hL : L ∈ H.sizes) (r : ℕ) : Prop :=
  H.hamiltonian L hL ∈ Blockade.localSpace b L r

theorem withinRange_mono (L : ℕ) (hL : L ∈ H.sizes) : Monotone (H.withinRange L hL) :=
  (Blockade.locality b L).mem_mono _

end BlockadeFamily
end Lean4QIntegrability
