module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Physical.Thermodynamic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace Lean4QIntegrability.QuasilocalHierarchy

variable {b : Boundary} (H : PhysicalChainFamily b)

/-- The physical spaces must be nonzero even below the length threshold. -/
def Applicable : Prop :=
  (∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) ∧
  (∀ L (hL : L ∈ H.sizes), (H.hamiltonian L hL).IsHermitian) ∧
  2 ≤ H.dim ∧
  ∀ L (hL : L ∈ H.sizes), Nonempty (H.Basis L hL)

/-- At each range the approximant may be any member of the complex compressed local space. -/
def Approximable (L : ℕ) (hL : L ∈ H.sizes) (K ρ : ℝ) (A : H.Phys L hL) : Prop :=
  ∀ k : ℕ, ∃ D ∈ H.localSpace L hL k,
    Physical.hsSquared (A - D) ≤ K * ρ ^ k * Physical.hsSquared (Physical.centered A)

/-- One real space at one length witnesses the dimension, commutation and approximation bounds. -/
def Witness (L : ℕ) (hL : L ∈ H.sizes) (n : ℕ) (K ρ : ℝ)
    (V : Submodule ℝ (H.Phys L hL)) : Prop :=
  (∀ A ∈ V, A.IsHermitian) ∧
  1 ∈ V ∧ H.hamiltonian L hL ∈ V ∧
  n + Module.finrank ℝ (Submodule.span ℝ {1, H.hamiltonian L hL}) ≤ Module.finrank ℝ V ∧
  (∀ A ∈ V, ∀ F ∈ V, Commute A F) ∧
  ∀ A ∈ V, Approximable H L hL K ρ A

/-- For each requested number of extra directions, choose the constants before the length. -/
def Satisfies : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
    ∃ B : ℕ, ∀ L (hL : L ∈ H.sizes), B ≤ L →
      ∃ V : Submodule ℝ (H.Phys L hL), Witness H L hL n K ρ V

def criterion (b : Boundary) : Criterion (PhysicalChainFamily b) where
  applicable := Applicable
  property := Satisfies

def periodic : Criterion (PhysicalChainFamily .periodic) :=
  criterion .periodic

def openFree : Criterion (PhysicalChainFamily .openFree) :=
  criterion .openFree

end Lean4QIntegrability.QuasilocalHierarchy
