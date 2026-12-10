module

public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace Lean4QIntegrability.HokkyoNonintegrability

/-- Hilbert–Schmidt orthogonality on the product-basis matrix algebra. -/
def Orthogonal {d N : ℕ} (A B : Op (Fin d) (Fin N)) : Prop :=
  (A.conjTranspose * B).trace = 0

/-- Tensor products of two traceless factors span the strict two-site component. -/
def tracelessPairs (d : ℕ) : Submodule ℂ (Op (Fin d) (Fin 2)) :=
  Submodule.span ℂ {T | ∃ X Y : Matrix (Fin d) (Fin d) ℂ,
    X.trace = 0 ∧ Y.trace = 0 ∧ T = Op.tensor ![X, Y]}

/-- The Hilbert–Schmidt projection is specified by its image and orthogonal residual. -/
def IsStrictPart {d : ℕ} (h u : Op (Fin d) (Fin 2)) : Prop :=
  u ∈ tracelessPairs d ∧ ∀ T ∈ tracelessPairs d, Orthogonal T (h - u)

/-- On either endpoint of a bond, only the zero traceless matrix commutes with the
strict interaction. Both tests take arbitrary complex matrices. -/
def InjectiveInteraction {d : ℕ} (u : Op (Fin d) (Fin 2)) : Prop :=
  ∀ X : Matrix (Fin d) (Fin d) ℂ, X.trace = 0 →
    (Commute u (Op.site X 0) → X = 0) ∧ (Commute u (Op.site X 1) → X = 0)

/-- At each sufficiently large allowed size, the strict two-site solutions are exactly
the complex multiples of the periodic sum of the strict interaction. -/
def TwoLocalUnique (H : ChainFamily .periodic) (u : Op (Fin H.dim) (Fin 2)) : Prop :=
  ∃ B₂ : ℕ, ∃ h₆ : 6 ≤ B₂, ∀ N (hN : N ∈ H.sizes) (hB : B₂ ≤ N),
    ∀ X : Op (Fin H.dim) (Fin N),
      (X ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧
        (∀ Y ∈ Chain.rangeLE (Fin H.dim) .periodic N 1, Orthogonal Y X) ∧
        ⁅H.hamiltonian N hN, X⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N 2) ↔
      ∃ c : ℂ, X = c • Chain.translationSum .periodic ((by decide : 2 ≤ 6).trans (h₆.trans hB)) u

/-- Invariance of all matrix entries under the simultaneous unit translation of the
two configurations. The shift of a site is taken modulo the ring length. -/
def TranslationInvariant {d N : ℕ} (A : Op (Fin d) (Fin N)) : Prop :=
  ∀ s t, A (fun j => s (Chain.offset j 1)) (fun j => t (Chain.offset j 1)) = A s t

def Applicable (H : ChainFamily .periodic) : Prop :=
  2 ≤ H.dim ∧ (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧
  (∀ N (hN : N ∈ H.sizes),
    (H.hamiltonian N hN).IsHermitian ∧ TranslationInvariant (H.hamiltonian N hN)) ∧
  ∃ h u, ReshetikhinCondition.IsBondDensity H h ∧ IsStrictPart h u ∧
    InjectiveInteraction u ∧ TwoLocalUnique H u

def Satisfies (H : ChainFamily .periodic) : Prop :=
  ∃ B : ℕ, 6 ≤ B ∧ ∀ N (hN : N ∈ H.sizes), B ≤ N →
    ∀ Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 3,
      ⁅H.hamiltonian N hN, Q⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 →
        Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2

def criterion : Criterion (ChainFamily .periodic) where
  applicable := Applicable
  property := Satisfies

end Lean4QIntegrability.HokkyoNonintegrability
