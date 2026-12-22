module

public import Lean4QIntegrability.Core.Lattice.Chain

@[expose] public section

namespace Lean4QIntegrability
namespace Blockade

/-- A classical bit at each site, before the nearest-neighbour constraint. -/
abbrev Bits (L : ℕ) := Fin L → Fin 2

/-- Site zero is the first site. A one denotes an excitation. -/
def Legal (b : Boundary) {L : ℕ} (x : Bits L) : Prop :=
  ∀ i ∈ b.starts L 2, x i = 0 ∨ x (Chain.offset i 1) = 0

instance (b : Boundary) (L : ℕ) : DecidablePred (@Legal b L) :=
  fun x => by unfold Legal; infer_instance

abbrev Basis (b : Boundary) (L : ℕ) := {x : Bits L // Legal b x}
abbrev Phys (b : Boundary) (L : ℕ) := Matrix (Basis b L) (Basis b L) ℂ

/-- On a six-site ring, only 18 of the 64 bit strings satisfy the blockade. -/
theorem card_periodic_six : Fintype.card (Basis .periodic 6) = 18 := by decide +kernel

/-- Periodicity forbids simultaneous excitations at both ends of the written string. -/
theorem periodic_seam {n : ℕ} {x : Bits (n + 1)} (hx : Legal .periodic x) :
    x (Fin.last n) = 0 ∨ x 0 = 0 := by
  have h : Chain.offset (Fin.last n) 1 = 0 := Fin.ext (by simp)
  simpa only [h] using hx (Fin.last n) (Finset.mem_univ _)

end Blockade

/-- A family of Hamiltonians acting on legal configurations at each allowed length. -/
structure BlockadeFamily (b : Boundary) where
  sizes : Set ℕ
  positive : ∀ L ∈ sizes, 0 < L
  hamiltonian : (L : ℕ) → L ∈ sizes → Blockade.Phys b L

end Lean4QIntegrability
