module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Physical.Adapters
public import Lean4QIntegrability.Core.Spin.Pauli
public import Mathlib.Algebra.Ring.Commute

@[expose] public section

namespace Lean4QIntegrability.ConstrainedReshetikhinCondition
noncomputable section

abbrev Density (s : ℕ) := Op (Fin 2) (Fin s)

def P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

def n : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

/-- Put the full two-site matrix between the empty-site projectors. -/
def outerFour (A : Density 2) : Density 4 :=
  Matrix.of fun x y =>
    P (x 0) (y 0) * A ![x 1, x 2] ![y 1, y 2] * P (x 3) (y 3)

/-- The shorter words have identity factors to their right. The cases outside
two through four are never used by a representing pair. -/
def generators : (s : ℕ) → Set (Density s)
  | 2 => {1, Op.tensor ![P, 1], Op.tensor ![P, P]}
  | 3 => {1, Op.tensor ![P, 1, 1], Op.tensor ![P, P, 1]} ∪
      Set.range fun A => Op.tensor ![P, A, P]
  | 4 => {1, Op.tensor ![P, 1, 1, 1], Op.tensor ![P, P, 1, 1]} ∪
      (Set.range fun A => Op.tensor ![P, A, P, 1]) ∪ Set.range outerFour
  | _ => ∅

/-- The complex density space `𝒜_s`, with no Hermiticity restriction. -/
def densitySpace (s : ℕ) : Submodule ℂ (Density s) :=
  Submodule.span ℂ (generators s)

def three (h₁₁ h₁₂ h₂₂ : ℝ) : Density 3 :=
  (h₁₁ : ℂ) • Op.tensor ![P, P, P] +
  (h₁₂ : ℂ) • Op.tensor ![P, Pauli.matrix .X, P] +
  (h₂₂ : ℂ) • Op.tensor ![P, n, P]

def four (h₁₁ h₁₂ h₂₂ g₁₁ g₁₂ g₂₃ : ℝ) : Density 4 :=
  let X := Pauli.matrix .X
  let Y := Pauli.matrix .Y
  (h₁₁ : ℂ) • Op.tensor ![P, P, P, 1] +
  (h₁₂ : ℂ) • Op.tensor ![P, X, P, 1] +
  (h₂₂ : ℂ) • Op.tensor ![P, n, P, 1] +
  (g₁₁ : ℂ) • Op.tensor ![P, P, P, P] +
  (g₁₂ : ℂ) • (Op.tensor ![P, X, P, P] + Op.tensor ![P, P, X, P]) +
  ((g₂₃ : ℂ) / 2) • (Op.tensor ![P, X, X, P] + Op.tensor ![P, Y, Y, P])

/-- In the four-site case the bare flip coefficient is allowed to vanish. -/
def HamiltonianForm : (r : ℕ) → Density r → Prop
  | 3, h => ∃ h₁₁ h₁₂ h₂₂ : ℝ, h₁₂ ≠ 0 ∧ h = three h₁₁ h₁₂ h₂₂
  | 4, h => ∃ h₁₁ h₁₂ h₂₂ g₁₁ g₁₂ g₂₃ : ℝ, (h₁₂, g₁₂, g₂₃) ≠ (0, 0, 0) ∧
      h = four h₁₁ h₁₂ h₂₂ g₁₁ g₁₂ g₂₃
  | _, _ => False

variable {r s L : ℕ}

/-- Sum over the full ring, then compress to the legal bit strings. -/
def densitySum (hL : s ≤ L) (q : Density s) : Blockade.Phys .periodic L :=
  Blockade.compress .periodic L (Chain.translationSum .periodic hL q)

/-- Membership in `𝒟_{L,s}` allows a fresh choice of density at each size. -/
def InRange (hL : s ≤ L) (Q : Blockade.Phys .periodic L) : Prop :=
  ∃ q ∈ densitySpace s, densitySum hL q = Q

/-- One density at all allowed sizes from `2r`, with a real shift for each size. -/
def Represents (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) : Prop :=
  HamiltonianForm r h ∧
  ∀ L (hL : L ∈ B.sizes) (_ : 2 * r ≤ L),
    (∃ c : ℝ, B.hamiltonian L hL - densitySum (by omega) h = (c : ℂ) • 1) ∧
    ¬ InRange (show r - 1 ≤ L by omega) (B.hamiltonian L hL)

/-- The products inside each commutator are full-space products. The offsets
`i.val + 1` run from one through `r − 1`. -/
def commutatorSum (hL : r ≤ L) (h : Density r) : Blockade.Phys .periodic L :=
  let atSite := fun j : Fin L => Op.embed (Chain.shift j hL) h
  Blockade.compress .periodic L
    (∑ j : Fin L, ⁅atSite j, ∑ i : Fin (r - 1), atSite (Chain.offset j (i.val + 1))⁆)

def Higher (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) : Prop :=
  ∃ t : ℕ, ∃ _ : 2 * r ≤ t, ∀ L (_ : L ∈ B.sizes) (_ : t ≤ L),
    ¬ InRange (show r ≤ L by omega) (commutatorSum (show r ≤ L by omega) h)

/-- A single complex correction density works on the entire tail. Both
commutators here are taken in the physical space. -/
def Correctable (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) : Prop :=
  ∃ q ∈ densitySpace r, ∃ t : ℕ, ∃ _ : 2 * r ≤ t, ∀ L (hL : L ∈ B.sizes) (_ : t ≤ L),
    ⁅B.hamiltonian L hL, densitySum (show r ≤ L by omega) q⁆ =
      -⁅B.hamiltonian L hL, commutatorSum (show r ≤ L by omega) h⁆

def Applicable (H : PhysicalChainFamily .periodic) : Prop :=
  ∃ B : BlockadeFamily .periodic, H = B.toPhysical ∧
    (∀ m : ℕ, ∃ L ∈ B.sizes, m ≤ L) ∧
    (∀ L (hL : L ∈ B.sizes), (B.hamiltonian L hL).IsHermitian ∧
      B.hamiltonian L hL ∈ Blockade.localSpace .periodic L 4) ∧
    ∃ r h, Represents B r h

def Satisfies (H : PhysicalChainFamily .periodic) : Prop :=
  ∃ B : BlockadeFamily .periodic, H = B.toPhysical ∧
    ∃ r h, Represents B r h ∧ Higher B r h ∧ Correctable B r h

def periodic : Criterion (PhysicalChainFamily .periodic) where
  applicable := Applicable
  property := Satisfies

end
end Lean4QIntegrability.ConstrainedReshetikhinCondition
