module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RestrictedCut
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.SeparatedFactors
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Regular six-vertex factors on disjoint physical bonds commute coefficient by
coefficient. The whole restricted transfer factors for any separated partition. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open PowerSeries
open XXX (Spin windowEmbed OpenSeparated)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint)

private noncomputable def factor {n : ℕ} (q : ℂ) (S : Finset (Fin (n + 1))) (j : Fin n) :
    PowerSeries (Op Spin (Fin (n + 1))) := if j.succ ∈ S then
      PowerSeries.map (windowEmbed (cutBond j)).toRingHom (localGateSeries q) else 1

private theorem factor_commute {n : ℕ} (q : ℂ) {S T : Finset (Fin (n + 1))} (sep : OpenSeparated S T)
    (i j : Fin n) : Commute (factor q S i) (factor q T j) := by
  unfold factor
  split
  · rename_i hi
    split
    · rename_i hj
      have far := sep i.succ hi j.succ hj
      have disjoint (a b : Fin 2) : cutBond i a ≠ cutBond j b := by
        intro eq
        have h := congrArg Fin.val eq
        have value (l : Fin n) (x : Fin 2) : (cutBond l x).val = l.val + x.val := by
          fin_cases x <;> rfl
        rw [value, value] at h
        have := a.isLt
        have := b.isLt
        simp only [Fin.val_succ] at far
        omega
      apply PowerSeries.ext
      intro k
      rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap, coeff_mul]
      apply Finset.sum_congr rfl
      intro ab _
      simp only [coeff_map]
      exact (commute_embed_of_disjoint _ _ disjoint _ _).eq
    · exact Commute.one_right _
  · exact Commute.one_left _

theorem restrictedSeries_separated {n : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0)
    {S T : Finset (Fin (n + 1))} (cs : 0 ∉ S) (ct : 0 ∉ T) (sep : OpenSeparated S T) :
    restrictedSeries q (S ∪ T) = restrictedSeries q S * restrictedSeries q T ∧
      Commute (restrictedSeries q S) (restrictedSeries q T) := by
  rw [restrictedSeries_cut q hq _ (by simpa using And.intro cs ct), restrictedSeries_cut q hq S cs,
    restrictedSeries_cut q hq T ct]
  change (List.ofFn (factor q (S ∪ T))).prod =
    (List.ofFn (factor q S)).prod * (List.ofFn (factor q T)).prod ∧ _
  have split (i : Fin n) : factor q (S ∪ T) i = factor q S i * factor q T i := by
    by_cases a : i.succ ∈ S <;> by_cases b : i.succ ∈ T <;> simp [factor, a, b]
    have := sep i.succ a i.succ b
    omega
  constructor
  · rw [show factor q (S ∪ T) = fun i => factor q S i * factor q T i from funext split]
    exact XXX.product_split _ _ (factor_commute q sep)
  · apply Commute.list_prod_left
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    apply Commute.list_prod_right
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact factor_commute q sep i j

theorem restrictedSeries_unit_of_cut {n : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0)
    (T : Finset (Fin (n + 1))) (cut : 0 ∉ T) : coeff 0 (restrictedSeries q T) = 1 := by
  rw [restrictedSeries_cut q hq T cut, coeff_zero_eq_constantCoeff_apply, map_list_prod, List.map_ofFn]
  have entry (i : Fin n) : constantCoeff (if i.succ ∈ T then
      PowerSeries.map (windowEmbed (cutBond i)).toRingHom (localGateSeries q) else 1) = 1 := by
    split
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, localGateSeries_constant q hq, map_one]
    · simp
  have all := funext entry
  change (List.ofFn (fun j : Fin n => constantCoeff (if j.succ ∈ T then
    PowerSeries.map (windowEmbed (cutBond j)).toRingHom (localGateSeries q) else 1))).prod = 1
  rw [all]
  simp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
