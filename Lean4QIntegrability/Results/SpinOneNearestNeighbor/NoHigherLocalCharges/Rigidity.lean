module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# A finite test for endpoint rigidity

Two successive corrections X and Y need not have equal coefficients.
The local growth equation couples the slices U of X to the slices V of Y
through [Uᵢ,Gⱼ] = [Gᵢ,Vⱼ]. Scalar parts of all slices are invisible.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open scoped Matrix
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

abbrev Site := Matrix (Fin 3) (Fin 3) ℂ
abbrev Bond := Op (Fin 3) (Fin 2)
abbrev Triple := Op (Fin 3) (Fin 3)
abbrev Frame := Fin 5 → Site

def Scalar (A : Site) : Prop := ∃ c : ℂ, A = c • (1 : Site)

theorem scalar_of_entries (A : Site) (a : A 0 0 = A 2 2)
    (b : A 0 1 = 0) (c : A 0 2 = 0) (d : A 1 0 = 0) (e : A 1 1 = A 2 2)
    (f : A 1 2 = 0) (g : A 2 0 = 0) (h : A 2 1 = 0) : Scalar A := by
  refine ⟨A 2 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, d, e, f, g, h]

theorem Scalar.lie {A : Site} (h : Scalar A) (B : Site) : ⁅A,B⁆ = 0 := by
  obtain ⟨c,rfl⟩ := h
  simp [Ring.lie_def]

theorem Scalar.trace_eq_zero {A : Site} (h : Scalar A) (tr : A.trace = 0) : A = 0 := by
  obtain ⟨c,rfl⟩ := h
  simp [Matrix.trace_smul] at tr
  simp [tr]

def Link (G U T V : Site) : Prop := ⁅U,T⁆ = ⁅G,V⁆

theorem Link.swap {G U T V : Site} (h : Link G U T V) : Link T V G U := by
  unfold Link
  have e : ⁅U,T⁆ = ⁅G,V⁆ := h
  rw [← lie_skew V G, ← lie_skew T U, e]

theorem Link.propagate {G U T V : Site} (h : Link G U T V) {c : ℂ}
    (lead : Scalar (U - c • G)) : ⁅G, V - c • T⁆ = 0 := by
  have e := lead.lie T
  rw [sub_lie, smul_lie, show ⁅U,T⁆ = ⁅G,V⁆ from h] at e
  rwa [lie_sub, lie_smul]

/-- The two nonzero hopping directions at the front of each frame
detect all nonscalar matrices. -/
structure Rigid (G : Frame) : Prop where
  detects : ∀ A : Site, ⁅G 0,A⁆ = 0 → ⁅G 1,A⁆ = 0 → Scalar A
  fixes : ∀ U V : Frame, (∀ i j, Link (G i) (U i) (G j) (V j)) →
    ∃ c : ℂ, Scalar (U 0 - c • G 0) ∧ Scalar (U 1 - c • G 1)

def dipole : Frame := ![
  !![0,1,0; 0,0,1; 0,0,0],
  !![0,0,0; 1,0,0; 0,1,0],
  !![1,0,0; 0,0,0; 0,0,-1],
  0, 0]

def quadrupole : Frame := ![
  !![0,1,0; 0,0,-1; 0,0,0],
  !![0,0,0; 1,0,0; 0,-1,0],
  !![1,0,0; 0,-2,0; 0,0,1],
  !![0,0,1; 0,0,0; 0,0,0],
  !![0,0,0; 0,0,0; 1,0,0]]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
