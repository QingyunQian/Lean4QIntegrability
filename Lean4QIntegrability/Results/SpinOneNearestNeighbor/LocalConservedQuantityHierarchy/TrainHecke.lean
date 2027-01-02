module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainShift
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.SignedField
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.PerkSchultz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commuting hierarchies for the Hecke chains

The signed exchange allows an independent diagonal single-ion term.
It preserves the multiset of colors on each bond.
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
open Hecke (matrix start act oriented_density signed_density residual hermitian correction)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial (all_three)

theorem hecke_quad {a b c d s : ℂ} (h : Hecke.Weights a b c d s) :
    Quadratic (matrix a b c d s) 1 d 0 := by
  constructor
  · rw [Hecke.square a b c d s h, one_smul]
  · rw [Hecke.constant_braid a b c d s h, zero_smul, add_zero]

theorem hecke_ladders {a b c d s : ℂ} (h : Hecke.Weights a b c d s) :
    Ladders (centered (matrix a b c d s) d) ∧
      Ladders (mirror (centered (matrix a b c d s) d)) := by
  have hs : s ≠ 0 := by intro e; simpa [e] using h.sign
  constructor
  · refine ⟨s,s,s,s,1,hs,hs,hs,hs,?_,?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slice, centered, matrix, act, raise, lower, funext_iff, Fin.forall_fin_succ]
  · refine ⟨s,s,s,s,1,hs,hs,hs,hs,?_,?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slice, mirror, centered, matrix, act, raise, lower, funext_iff, Fin.forall_fin_succ]

theorem hecke_field (a b c d s : ℂ) (v : Site → ℂ) (u : ℂ) :
    Preserves v (specialize (linearGate (centered (matrix a b c d s) d)) u) := by
  rw [linear_eval]
  intro i j k l h
  by_cases eq : i = l ∧ k = j
  · rw [eq.1, eq.2]
  by_cases sw : i = j ∧ k = l
  · rw [sw.1, sw.2, add_comm]
  exfalso
  apply h
  have zero : matrix a b c d s ![i,k] ![l,j] = 0 := by
    clear h
    revert j l
    apply all_three <;> apply all_three <;>
      intro eq sw <;> simp [matrix, act, eq, sw]
  have ne : ![i,k] ≠ (![l,j] : Config 2) := by
    simp [funext_iff, Fin.forall_fin_succ, eq]
  simp [block, centered, zero, ne]

theorem perk_family (p : Parameters) (hp : perkSchultz p) :
    Satisfies (periodic.family p) := by
  obtain ⟨l, q, hn, hK, hv⟩ := hp
  have hl : l ≠ 0 := left_ne_zero_of_mul hn
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hn
  have h : (q : ℂ) ^ 2 = 1 + ((q : ℂ) - 1 / q) * q := by
    field_simp
    ring
  have hw : Hecke.Weights q q q ((q : ℂ) - 1 / q) 1 := ⟨h,h,h,one_pow _⟩
  obtain ⟨r,s⟩ := hecke_ladders hw
  exact shifted_hierarchy (hecke_quad hw) r s p (diagonal_shift p _) (neg_ne_zero.mpr hl)
    (-((q : ℂ) + 1 / q) / 6) (by simp) (oriented_density p hK hv)

private theorem sign (a : ℝ) (ha : isSign a) : (a : ℂ) ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

theorem hyc1_family (p : Parameters) (hp : hyc1 p) : Satisfies (periodic.family p) := by
  obtain ⟨t, a, s, b, h, ht, ha, hs, hb, hp⟩ := hp
  have hw : Hecke.Weights a b a 0 s :=
    ⟨by simpa using sign a ha, by simpa using sign b hb, by simpa using sign a ha, sign s hs⟩
  let u := t * (h - 2 * (a - b) / 9)
  obtain ⟨herm, gen⟩ := Dressing.to_first p _ (Matrix.diagonal (residual u))
    (hermitian u) (signed_density p hp)
  have hy : star (correction a b) = correction a b := by simp [correction]
  have e : (centered (matrix a b a 0 s) 0).IsHermitian := hermitian_shift ht hy herm
  obtain ⟨r,l⟩ := hecke_ladders hw
  exact field_hierarchy (linear_regular _) ((hecke_quad hw).center.compatible e) p
    (linear_tangent _) (r.injective l) t (correction a b) (residual u)
    (hecke_field _ _ _ _ _ _) gen

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
