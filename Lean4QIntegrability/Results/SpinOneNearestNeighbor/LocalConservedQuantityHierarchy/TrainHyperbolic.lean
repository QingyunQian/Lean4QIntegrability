module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainTwin
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainFusion
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Physical matching for HYC6, Zamolodchikov–Fateev and XXC
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (splitBond splitBond_generates)
open Lean4QIntegrability.LocalConservedQuantityHierarchy (Satisfies)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open XXC (raw linear)

theorem fusion_family (p : Parameters) {t x s : ℝ} (hs : isSign s)
    (hp : scaledAxial p t ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18)
      ((s + 2 * x) / 2) 1 (4 * (1 - x ^ 2) / 9)) : Satisfies (periodic.family p) := by
  let q := -2 * (x : ℂ)
  have hsq : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hM := Fused.realization q s hsq (by simp [q]) (by simp)
  have he : weights ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18)
      ((s + 2 * x) / 2) 1 (4 * (1 - x ^ 2) / 9) =
      Weights.mk (1 - q ^ 2 / 2) (q ^ 2 / 2) (q ^ 2 / 2 - 1) s q 1 := by
    unfold weights q
    push_cast
    congr 1 <;> ring
  have ne : (s : ℂ) ≠ 0 := by intro e; simp [e] at hsq
  refine hM.hierarchy (Or.inl ne) p (splitBond_generates p) t ((16 * (x : ℂ) ^ 2 - 1) / 9) ?_
  rw [standard p hp, he, Fusion.start_eq]
  unfold q
  push_cast
  module

theorem hyc6_family (p : Parameters) (hp : hyc6 p) : Satisfies (periodic.family p) := by
  obtain ⟨t, s, x, -, hs, -, -, h⟩ := hp
  exact fusion_family p hs h

theorem zf_family (p : Parameters) (hp : zf p) : Satisfies (periodic.family p) := by
  obtain ⟨t, x, -, hK, hv, hoff⟩ := hp
  apply fusion_family (t := -t) (x := x) (s := -1) p (Or.inr rfl)
  refine ⟨?_, ?_, hoff⟩
  · rw [hK]
    congr 1 <;> ring
  · rw [hv]
    ring

theorem xxc_density (p : Parameters) (l x : ℝ)
    (hp : scaledAxial p l 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9)) :
    splitBond p = ((-l : ℝ) : ℂ) •
      (raw x x 1 + (-5 * (x : ℂ) / 9) • (1 : Bond)) := by
  have he : weights 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9) =
      Weights.mk (-(x : ℂ)) (-(x : ℂ)) (-(x : ℂ)) (-1) 0 0 := by
    unfold weights
    push_cast
    congr 1 <;> ring
  rw [standard p hp, he]
  change (l : ℂ) • raw (-(x : ℂ)) (-(x : ℂ)) (-1) + _ = _
  rw [linear, linear (x : ℂ) (x : ℂ) 1]
  push_cast
  module

theorem xxc_family (p : Parameters) (hp : xxc p) : Satisfies (periodic.family p) := by
  obtain ⟨l, x, -, hK, hv⟩ := hp
  have h : scaledAxial p l 0 (-1 / 2) (-2 * x / 9) (-1 / 2) 0 (-2 * x / 9) := by
    have eq : l * (-2 * x / 9) = -2 * l * x / 9 := by ring
    have half : l * (-1 / 2) = -l / 2 := by ring
    refine ⟨by rw [hK, axialExchange, eq, half]; simp, by rw [hv, eq]; rfl, ?_⟩
    intro i hi
    rw [hv]
    fin_cases i <;> first | rfl | contradiction
  let a : Bool → ℂ := fun _ => x
  have ok := Twin.realization ((x : ℂ) ^ 2 - 1) a (fun _ => rfl) (by simp [a])
  refine ok.hierarchy (Or.inl one_ne_zero) p (splitBond_generates p)
    ((-l : ℝ) : ℂ) (-5 * (x : ℂ) / 9) ?_
  rw [Twin.start_eq]
  exact xxc_density p l x h

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
