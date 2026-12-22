module

public import Lean4QIntegrability.Core.Blockade.WordOccupation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Two-site occupation commutators in blockade word coordinates

Multiplying by an occupation fixes the corresponding output or input bit.
When both bits are occupied, the terms that erase this common site disappear.
Their sum had the opposite sign to the coefficient of the shorter word. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary}

private theorem common_erase (U V : Basis b L) (i : Fin L) :
    commonSites (eraseSites U {i}) (eraseSites V {i}) = (commonSites U V).erase i := by
  ext j
  by_cases e : j = i <;> simp [e]

private theorem erase_first (U : Basis b L) (i : Fin L) (t : Finset (Fin L)) :
    eraseSites (eraseSites U {i}) t = eraseSites U (insert i t) := by
  apply Subtype.ext
  funext j
  by_cases e : j = i <;> simp [e]

/-- Left multiplication by an occupation can also create a number letter. -/
theorem wordCoeff_occupation_mul (i : Fin L) (Q : Phys b L) (U V : Basis b L) :
    wordCoeff U V (occupation b i * Q) =
      (U.val i).val * wordCoeff U V Q +
      if i ∈ commonSites U V then wordCoeff (eraseSites U {i}) (eraseSites V {i}) Q else 0 := by
  rw [add_comm, ← sub_eq_iff_eq_add, wordCoeff_apply U V, wordCoeff_apply U V,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases h : i ∈ commonSites U V
  · rw [ite_eq_left h, ← Finset.insert_erase h, Finset.sum_powerset_insert (Finset.notMem_erase _ _),
      ← Finset.sum_add_distrib, wordCoeff_apply, common_erase]
    apply Finset.sum_congr rfl
    intro t ht
    have hi : i ∉ t := Finset.notMem_of_mem_powerset_of_notMem ht (Finset.notMem_erase _ _)
    have hu := (mem_commonSites.mp h).1
    rw [Finset.card_insert_of_notMem hi, pow_succ, erase_first, erase_first]
    simp [occupation, Matrix.diagonal_mul, hi, hu]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro t ht
    have hi := Finset.notMem_of_mem_powerset_of_notMem ht h
    simp only [occupation, Matrix.diagonal_mul, eraseSites_apply, ite_eq_right hi]
    ring

theorem wordCoeff_mul_occupation (i : Fin L) (Q : Phys b L) (U V : Basis b L) :
    wordCoeff U V (Q * occupation b i) =
      (V.val i).val * wordCoeff U V Q +
      if i ∈ commonSites U V then wordCoeff (eraseSites U {i}) (eraseSites V {i}) Q else 0 := by
  have diff := wordCoeff_occupation_lie i Q U V
  rw [Ring.lie_def, map_sub, wordCoeff_occupation_mul] at diff
  linear_combination -diff

/-- The direct bit-product difference and the two possible single-site erasures
give the whole commutator. The formula also holds when the two sites coincide. -/
theorem wordCoeff_occupationPair_lie (i j : Fin L) (Q : Phys b L) (U V : Basis b L) :
    wordCoeff U V ⁅occupation b i * occupation b j, Q⁆ =
      (if i ∈ commonSites U V then
        ((U.val j).val - (V.val j).val : ℂ) * wordCoeff (eraseSites U {i}) (eraseSites V {i}) Q
       else 0) +
      (if j ∈ commonSites U V then
        ((U.val i).val - (V.val i).val : ℂ) * wordCoeff (eraseSites U {j}) (eraseSites V {j}) Q
       else 0) +
      ((U.val i).val * (U.val j).val - (V.val i).val * (V.val j).val : ℂ) * wordCoeff U V Q := by
  have product : ⁅occupation b i * occupation b j, Q⁆ =
      occupation b i * ⁅occupation b j, Q⁆ + ⁅occupation b i, Q⁆ * occupation b j := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]
  have erased (a d : Fin L) :
      (if a ∈ commonSites U V then
        wordCoeff (eraseSites U {a}) (eraseSites V {a}) ⁅occupation b d, Q⁆ else 0) =
      (if a ∈ commonSites U V then
        ((U.val d).val - (V.val d).val : ℂ) * wordCoeff (eraseSites U {a}) (eraseSites V {a}) Q
       else 0) := by
    split
    · rename_i active
      rw [wordCoeff_occupation_lie]
      obtain ⟨hu, hv⟩ := mem_commonSites.mp active
      by_cases e : d = a <;> simp [e, hu, hv]
    · rfl
  rw [product, map_add, wordCoeff_occupation_mul, wordCoeff_mul_occupation, erased, erased,
    wordCoeff_occupation_lie, wordCoeff_occupation_lie]
  ring

/-- On unrestricted labels the legality guard must include the erased terms.
Clearing one shared excitation can turn an illegal label into a legal one. -/
theorem atomCoeff_occupationPair_lie (i j : Fin L) (Q : Phys b L) (u v : Bits L) :
    atomCoeff b u v ⁅occupation b i * occupation b j, Q⁆ =
      if Legal b u ∧ Legal b v then
        (if u i = 1 ∧ v i = 1 then
          ((u j).val - (v j).val : ℂ) * atomCoeff b (clearBits u {i}) (clearBits v {i}) Q
         else 0) +
        (if u j = 1 ∧ v j = 1 then
          ((u i).val - (v i).val : ℂ) * atomCoeff b (clearBits u {j}) (clearBits v {j}) Q
         else 0) +
        ((u i).val * (u j).val - (v i).val * (v j).val : ℂ) * atomCoeff b u v Q
      else 0 := by
  by_cases hu : Legal b u
  · by_cases hv : Legal b v
    · rw [ite_eq_left ⟨hu, hv⟩, atomCoeff_of_legal hu hv,
        atomCoeff_of_legal (hu.clearBits {i}) (hv.clearBits {i}),
        atomCoeff_of_legal (hu.clearBits {j}) (hv.clearBits {j}), wordCoeff_occupationPair_lie]
      simp only [mem_commonSites]
      rfl
    · simp [hv, atomCoeff_eq_zero_of_not_legal_right _ hv]
  · simp [hu, atomCoeff_eq_zero_of_not_legal_left hu _]

end
end Lean4QIntegrability.Blockade
