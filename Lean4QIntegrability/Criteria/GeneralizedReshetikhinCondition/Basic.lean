module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic

@[expose] public section

namespace Lean4QIntegrability.GeneralizedReshetikhinCondition

open ReshetikhinCondition (IsBondDensity leftBond rightBond)

variable {d N : ℕ}

/-- The Hilbert–Schmidt projection onto the tensor product of the traceless algebras.
Each partial trace sums over the omitted factor in the product basis. -/
noncomputable def strictPart (h : Op (Fin d) (Fin 2)) : Op (Fin d) (Fin 2) :=
  let tr₂ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun x y => ∑ z, h ![x, z] ![y, z]
  let tr₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun x y => ∑ z, h ![z, x] ![z, y]
  h - (d : ℂ)⁻¹ • Op.site tr₂ 0 - (d : ℂ)⁻¹ • Op.site tr₁ 1 +
    (h.trace / (d : ℂ) ^ 2) • 1

/-- Translate the ordered three-site commutator around the ring and add the
translates of the two-site correction, including the bond across the seam. -/
def charge (h₃ : 3 ≤ N) (u A : Op (Fin d) (Fin 2)) : Op (Fin d) (Fin N) :=
  Complex.I • Chain.translationSum .periodic h₃ ⁅leftBond u, rightBond u⁆ +
    Chain.translationSum .periodic ((by decide : 2 ≤ 3).trans h₃) A

def Applicable (H : ChainFamily .periodic) : Prop :=
  2 ≤ H.dim ∧ (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧
  (∀ N (hN : N ∈ H.sizes), (H.hamiltonian N hN).IsHermitian ∧
    HokkyoNonintegrability.TranslationInvariant (H.hamiltonian N hN)) ∧
  ∃ h, IsBondDensity H h ∧ strictPart h ≠ 0

def Satisfies (H : ChainFamily .periodic) : Prop :=
  ∃ h, IsBondDensity H h ∧ ∃ A : Op (Fin H.dim) (Fin 2), A.IsHermitian ∧
    ∃ B : ℕ, ∃ h₆ : 6 ≤ B, ∀ N (hN : N ∈ H.sizes) (hB : B ≤ N),
      let Q := charge ((by decide : 3 ≤ 6).trans (h₆.trans hB)) (strictPart h) A
      Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 3 ∧
      Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧ Commute (H.hamiltonian N hN) Q

def criterion : Criterion (ChainFamily .periodic) where
  applicable := Applicable
  property := Satisfies

end Lean4QIntegrability.GeneralizedReshetikhinCondition
