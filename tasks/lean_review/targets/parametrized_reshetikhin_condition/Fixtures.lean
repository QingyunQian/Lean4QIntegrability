import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Basic
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Knowledge.Pauli.NearestNeighbor

open Lean4QIntegrability
open ReshetikhinCondition (leftBond rightBond IsBondDensity)
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace ReviewChecks

/-- At one site the reviewer chose |0⟩⟨1|. Above one site the Hamiltonian is ∑ Zⱼ. -/
private def fieldFamily : ChainFamily .periodic where
  dim := 2
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian N hN := if N = 1 then
    Matrix.of fun s t => if s ⟨0, hN⟩ = 0 ∧ t ⟨0, hN⟩ = 1 then 1 else 0
    else ∑ j : Fin N, Op.site Pauli.Z.matrix j

private def quadratic : ChainFamily .periodic where
  dim := 2
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian N _ := (N : ℂ)^2 • 1

private def singleSize : ChainFamily .periodic where
  dim := 2
  sizes := {2}
  positive N h := by obtain rfl : N = 2 := h; decide
  hamiltonian _ _ := 0

private theorem singleBounded : ¬ ∀ m : ℕ, ∃ N ∈ singleSize.sizes, m ≤ N := by
  intro h
  obtain ⟨N, allowed, large⟩ := h 3
  obtain rfl : N = 2 := allowed
  omega

private theorem zeroGen : IsBondDensity singleSize 0 := by
  refine ⟨Matrix.isHermitian_zero, ?_⟩
  intro N _ hn
  change Chain.translationSum .periodic hn (0 : Op (Fin 2) (Fin 2)) = 0
  simp [Chain.translationSum]

private theorem allPositiveUnbounded : ∀ m : ℕ, ∃ N ∈ {N : ℕ | 0 < N}, m ≤ N :=
  fun m => ⟨m+1, Nat.zero_lt_succ _, Nat.le_succ _⟩

end ReviewChecks
