module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
public import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open HokkyoNonintegrability
open scoped ComplexOrder

/-- A nonzero off-diagonal matrix unit is traceless and commutes with the zero bond.
Thus an injective interaction in dimension at least two cannot vanish. -/
public theorem strictPart_ne_zero {d : ℕ} (hd : 2 ≤ d) {u : Op (Fin d) (Fin 2)}
    (inj : InjectiveInteraction u) : u ≠ 0 := by
  rintro rfl
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let X := Matrix.single i j (1 : ℂ)
  have zero := (inj X (Matrix.trace_single_eq_of_ne i j 1 hij)).1 (Commute.zero_left _)
  have entry := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A i j) zero
  simp [X] at entry

/-- A representing density with injective strict part is outside the one-local space on
the bond itself. If the density were one-local, its strict part would be one-local and
orthogonal to itself. -/
public theorem density_not_range_one {d : ℕ} (hd : 2 ≤ d) {h u : Op (Fin d) (Fin 2)}
    (strict : IsStrictPart h u) (inj : InjectiveInteraction u) :
    h ∉ Chain.rangeLE (Fin d) .periodic 2 1 := by
  intro one
  have mem := Submodule.sub_mem _ one strict.1
  rw [sub_sub_cancel] at mem
  exact strictPart_ne_zero hd inj (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (strict.2 u mem))

/-- The generating bond density bounds the Hamiltonian range by two from size two,
including when the allowed lengths have gaps. -/
public theorem noHigher_applicable {H : ChainFamily .periodic} (scope : Applicable H) :
    NoHigherLocalCharges.Applicable H := by
  obtain ⟨dim, unbounded, symmetries, h, _, density, _⟩ := scope
  refine ⟨dim, unbounded, fun N hN => (symmetries N hN).1, 2, 2, ?_⟩
  intro N hN large
  rw [← density.2 N hN large]
  exact Chain.translationSum_mem_rangeLE large le_rfl h

/-- At the same threshold as the Hokkyo test, every conserved operator of range at most
three has range at most two. The operator may have site-dependent coefficients. -/
public theorem three_local_charges_drop {H : ChainFamily .periodic} (test : Satisfies H) :
    ∃ B : ℕ, 6 ≤ B ∧ ∀ N (hN : N ∈ H.sizes), B ≤ N →
      ∀ Q, Chain.IsLocalCharge .periodic 3 (H.hamiltonian N hN) Q →
        Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 := by
  obtain ⟨B, six, reduce⟩ := test
  refine ⟨B, six, ?_⟩
  intro N hN large Q charge
  apply reduce N hN large Q charge.1
  rw [charge.2.lie_eq]
  exact Submodule.zero_mem _

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
