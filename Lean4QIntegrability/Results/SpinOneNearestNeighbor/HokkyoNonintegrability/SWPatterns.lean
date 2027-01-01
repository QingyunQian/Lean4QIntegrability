module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.ActiveDipoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hokkyo nonintegrability for the six axial patterns `sw1` through `sw6`

All six patterns lie in `activeDipoles`, so `ActiveDipoles.both_of_activeDipoles`
provides endpoint injectivity and two-local uniqueness uniformly. The three
obstruction criteria (`e = 0`, `D = 0 ∧ E ≠ 0`, and `c = 0 ∧ E ≠ 0`) exhaust
the six patterns.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.ActiveDipoles
open Complex (I)

noncomputable section

private def diagWitness (c d e : ℝ) : Parameters :=
  ⟨axialExchange 1 1 c d e, 0⟩

private theorem diagWitness_activeDipoles (c d e : ℝ) :
    activeDipoles (diagWitness c d e) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [diagWitness, axialExchange]
  · simp [diagWitness, axialExchange]
  · simp [diagWitness, axialExchange]
  · intro i j hij _ _ _ _ _ _
    simp [diagWitness, axialExchange, Matrix.diagonal_apply_ne _ hij]
  · intro i _; rfl
  · simp [diagWitness, axialExchange]
  · simp [diagWitness, axialExchange]

private theorem satisfies_e_zero {p : Parameters} (hp : activeDipoles p)
    (he : (p.K 3 3, p.K 3 5) = (0, 0)) :
    Lean4QIntegrability.HokkyoNonintegrability.Satisfies (periodic.family p) := by
  have span := both_of_activeDipoles hp
  obtain ⟨hax, ha, hB⟩ := hp
  have hBc : ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ)) ≠ 0 :=
    (pair_ne_zero_iff_complex _ _).mp hB
  have hrq : (ofParams p).r + (ofParams p).q ≠ 0 := by
    change ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) + ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) +
      ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) - ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) ≠ 0
    have : ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) + ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) +
        ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ) - ((p.K 7 7 : ℂ) + I * (p.K 7 6 : ℂ))) =
        2 * ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ)) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hBc
  have he0 : (ofParams p).e = 0 := by
    obtain ⟨h33, h35⟩ := Prod.mk.inj he
    simp [ofParams, h33, h35]
  refine satisfies_of_both_obstructed p span ?_
  rw [splitBond_eq_ofParams hax]
  exact obstructed_add_scalar ((ofParams p).obstructed_of_e_zero ha hrq he0) _

private theorem satisfies_d_zero {p : Parameters} (hp : activeDipoles p)
    (hd : (p.K 7 7, p.K 7 6) = (0, 0)) (he : (p.K 3 3, p.K 3 5) ≠ (0, 0)) :
    Lean4QIntegrability.HokkyoNonintegrability.Satisfies (periodic.family p) := by
  have span := both_of_activeDipoles hp
  obtain ⟨hax, ha, hB⟩ := hp
  obtain ⟨h77, h76⟩ := Prod.mk.inj hd
  have hBc : ((p.K 0 0 : ℂ) + I * (p.K 0 1 : ℂ)) ≠ 0 :=
    (pair_ne_zero_iff_complex _ _).mp hB
  have hEc : ((p.K 3 3 : ℂ) + I * (p.K 3 5 : ℂ)) ≠ 0 :=
    (pair_ne_zero_iff_complex _ _).mp he
  have hr : (ofParams p).r ≠ 0 := by simpa [ofParams, h77, h76] using hBc
  have hqr : (ofParams p).q = (ofParams p).r := by simp [ofParams, h77, h76]
  have he' : (ofParams p).e ≠ 0 := by
    change 2 * ((p.K 3 3 : ℂ) + I * (p.K 3 5 : ℂ)) ≠ 0
    exact mul_ne_zero (by norm_num) hEc
  refine satisfies_of_both_obstructed p span ?_
  rw [splitBond_eq_ofParams hax]
  exact obstructed_add_scalar ((ofParams p).obstructed_of_q_eq_r ha hr hqr he') _

private theorem satisfies_c_zero {p : Parameters} (hp : activeDipoles p)
    (hc : p.K 4 4 = 0) (he : (p.K 3 3, p.K 3 5) ≠ (0, 0)) :
    Lean4QIntegrability.HokkyoNonintegrability.Satisfies (periodic.family p) := by
  have span := both_of_activeDipoles hp
  obtain ⟨hax, ha, _⟩ := hp
  have hEc : ((p.K 3 3 : ℂ) + I * (p.K 3 5 : ℂ)) ≠ 0 :=
    (pair_ne_zero_iff_complex _ _).mp he
  have he' : (ofParams p).e ≠ 0 := by
    change 2 * ((p.K 3 3 : ℂ) + I * (p.K 3 5 : ℂ)) ≠ 0
    exact mul_ne_zero (by norm_num) hEc
  refine satisfies_of_both_obstructed p span ?_
  rw [splitBond_eq_ofParams hax]
  exact obstructed_add_scalar ((ofParams p).obstructed_of_c_zero ha hc he') _

public theorem periodicSW1 :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.sw1 where
  nonempty := ⟨diagWitness 1 0 0, diagWitness_activeDipoles 1 0 0,
    by norm_num [diagWitness, axialExchange], by norm_num [diagWitness, axialExchange],
    by norm_num [diagWitness, axialExchange]⟩
  applicable (p : Parameters) hp := applicable_of_both p (both_of_activeDipoles hp.1)
  satisfies (p : Parameters) hp := satisfies_e_zero hp.1 hp.2.2.2

public theorem periodicSW2 :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.sw2 where
  nonempty := ⟨diagWitness 1 0 2, diagWitness_activeDipoles 1 0 2,
    by norm_num [diagWitness, axialExchange], by norm_num [diagWitness, axialExchange],
    by norm_num [diagWitness, axialExchange]⟩
  applicable (p : Parameters) hp := applicable_of_both p (both_of_activeDipoles hp.1)
  satisfies (p : Parameters) hp := satisfies_d_zero hp.1 hp.2.2.1 hp.2.2.2

public theorem periodicSW3 :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.sw3 where
  nonempty := ⟨diagWitness 0 1 2, diagWitness_activeDipoles 0 1 2,
    by norm_num [diagWitness, axialExchange], by norm_num [diagWitness, axialExchange],
    by norm_num [diagWitness, axialExchange]⟩
  applicable (p : Parameters) hp := applicable_of_both p (both_of_activeDipoles hp.1)
  satisfies (p : Parameters) hp := satisfies_c_zero hp.1 hp.2.1 hp.2.2.2

public theorem periodicSW4 :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.sw4 where
  nonempty := ⟨diagWitness 1 1 0, diagWitness_activeDipoles 1 1 0,
    by norm_num [diagWitness, axialExchange], by norm_num [diagWitness, axialExchange],
    by norm_num [diagWitness, axialExchange]⟩
  applicable (p : Parameters) hp := applicable_of_both p (both_of_activeDipoles hp.1)
  satisfies (p : Parameters) hp := satisfies_e_zero hp.1 hp.2.2.2

public theorem periodicSW5 :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.sw5 where
  nonempty := ⟨diagWitness 0 0 2, diagWitness_activeDipoles 0 0 2,
    by norm_num [diagWitness, axialExchange], by norm_num [diagWitness, axialExchange],
    by norm_num [diagWitness, axialExchange]⟩
  applicable (p : Parameters) hp := applicable_of_both p (both_of_activeDipoles hp.1)
  satisfies (p : Parameters) hp := satisfies_d_zero hp.1 hp.2.2.1 hp.2.2.2

public theorem periodicSW6 :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.sw6 where
  nonempty := ⟨diagWitness 0 1 0, diagWitness_activeDipoles 0 1 0,
    by norm_num [diagWitness, axialExchange], by norm_num [diagWitness, axialExchange],
    by norm_num [diagWitness, axialExchange]⟩
  applicable (p : Parameters) hp := applicable_of_both p (both_of_activeDipoles hp.1)
  satisfies (p : Parameters) hp := satisfies_e_zero hp.1 hp.2.2.2

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability
