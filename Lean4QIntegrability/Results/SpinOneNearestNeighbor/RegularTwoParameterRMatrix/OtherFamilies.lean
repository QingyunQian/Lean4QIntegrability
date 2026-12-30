module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Potts
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Hyc1
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Hyc2
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.TlQ
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.PerkSchultz
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.ClockSolution
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.ContractionFamilies
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.PerkSchultz
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SignedField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Periodic spin-one chains from clock, contraction and exchange solutions -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor

noncomputable section

private theorem unit_scale (a b c d e h : ℝ) :
    scaledAxial ⟨axialExchange a b c d e, diagonalField 0 h⟩ 1 a b c d e h := by
  refine ⟨by simp, by simp [diagonalField], ?_⟩
  intro i hi
  fin_cases i <;> first | rfl | contradiction

public theorem periodicPotts :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.potts where
  nonempty := ⟨⟨(-1 : ℝ) • clockSymm, diagonalField 0 1⟩, 1, one_ne_zero, rfl, rfl⟩
  applicable p _ := applicable p
  satisfies := Clock.satisfies

public theorem periodicHYC1 :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.hyc1 where
  nonempty := ⟨_, 1, 1, 1, 1, 0, one_ne_zero, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    unit_scale _ _ _ _ _ _⟩
  applicable p _ := applicable p
  satisfies := Hecke.hyc1_satisfies

public theorem periodicHYC2 :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.hyc2 where
  nonempty := ⟨_, 1, 1, one_ne_zero, Or.inl rfl, unit_scale _ _ _ _ _ _⟩
  applicable p _ := applicable p
  satisfies := Contraction.hyc2_satisfies

public theorem periodicTLQ :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.tlQ where
  nonempty := ⟨⟨_, _⟩, 1, 1, one_ne_zero, one_pos, rfl, rfl⟩
  applicable p _ := applicable p
  satisfies := Contraction.satisfies

public theorem periodicPerkSchultz :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.perkSchultz where
  nonempty := ⟨⟨_, _⟩, 1, 1, by norm_num, rfl, rfl⟩
  applicable p _ := applicable p
  satisfies := Hecke.perk_satisfies

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
