module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Mathlib.Tactic.FinCases

/-! # Column tests on two and three spin-one sites -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Columns

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix

noncomputable section

abbrev Pair := (Fin 2 → Fin 3) → ℂ

def pair (i j : Fin 3) : Pair := Pi.single ![i, j] 1

theorem pair_apply (i j : Fin 3) (s : Fin 2 → Fin 3) :
    pair i j s = if s 0 = i ∧ s 1 = j then 1 else 0 := by
  have h : s = ![i, j] ↔ s 0 = i ∧ s 1 = j := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hi, hj⟩
      funext a
      fin_cases a <;> assumption
  simp only [pair, Pi.single_apply, h]

theorem pair_ext {A B : Bond} (h : ∀ i j : Fin 3, A *ᵥ pair i j = B *ᵥ pair i j) :
    A = B := by
  apply Matrix.ext_of_mulVec_single
  intro s
  have e : ![s 0, s 1] = s := by funext i; fin_cases i <;> rfl
  simpa only [pair, e] using h (s 0) (s 1)

theorem triple_ext {A B : Op (Fin 3) (Fin 3)}
    (h : ∀ i j k : Fin 3, A *ᵥ ket i j k = B *ᵥ ket i j k) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro s
  have eq : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  simpa only [ket, eq] using h (s 0) (s 1) (s 2)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Columns
