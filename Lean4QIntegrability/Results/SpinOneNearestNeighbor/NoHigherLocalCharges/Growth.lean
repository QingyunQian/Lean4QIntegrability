module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Matching
public import Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.Telescoping
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Passing from ring growth to adjacent blocks

For a ring of at least six sites the top of every three-site summand
must vanish separately. This conclusion does not require that the
densities are translates of one another.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
open LocalCoordinates
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site site_mem_rangeLE_one)
open Chain (offset shift translationSum rangeLE)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

theorem within_left (A : Bond) (fits : 0 + 2 ≤ 3) :
    Op.embed (within 0 fits) A = leftBond A := by
  rw [leftBond]
  congr 1
  ext a
  fin_cases a <;> rfl

theorem within_right (A : Bond) (fits : 1 + 2 ≤ 3) :
    Op.embed (within 1 fits) A = rightBond A := by
  rw [rightBond]
  congr 1
  ext a
  fin_cases a <;> rfl

def growth (h A B : Bond) : Triple :=
  ⁅leftBond h, rightBond B⁆ - ⁅leftBond A, rightBond h⁆

variable {N : ℕ}

theorem short_of_mem (room : 6 ≤ N) (F : Density 3 N 3)
    (mem : assemble (by omega : 3 ≤ N) F ∈ rangeLE (Fin 3) .periodic N 2)
    (i : Fin N) : Short (F i) := by
  have hd : 0 < 3 := by decide
  have top := (assemble_lower_iff (siteBasis hd) (siteBasis_unit hd) (k := 2) room F).mp mem i
  have e := Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.split
    (siteBasis_unit hd) (k := 2) (F i) top
  rw [within_right, within_left, add_comm (rightBond _) (leftBond _)] at e
  exact ⟨_, _, e⟩

theorem growth_of_mem (room : 6 ≤ N) (h : Bond) (A : Density 3 N 2) (Z : Triple)
    (mem : translationSum .periodic (by omega : 3 ≤ N) Z +
      ⁅translationSum .periodic (by omega : 2 ≤ N) h, assemble (by omega : 2 ≤ N) A⁆ ∈
        rangeLE (Fin 3) .periodic N 2) :
    ∀ i, Short (Z + growth h (A i) (A (offset i 1))) := by
  have two : 2 ≤ N := by omega
  have three : 3 ≤ N := by omega
  rw [hamiltonian_lie_assemble (n := 1) three, ← add_assoc] at mem
  have low := assemble_mem_range two (fun j => internalBracket (n := 1) h (A j))
  have high := (Submodule.add_mem_iff_left _ low).mp mem
  change assemble three (fun _ => Z) +
    assemble three (fun j => growLeft (n := 1) h (A (offset j 1)) - growRight (n := 1) h (A j))
      ∈ _ at high
  rw [← map_add] at high
  have gl (U : Bond) : growLeft (n := 1) h U = ⁅leftBond h, rightBond U⁆ := by
    rw [growLeft, within_left, within_right]
  have gr (U : Bond) : growRight (n := 1) h U = ⁅leftBond U, rightBond h⁆ := by
    rw [growRight, within_left, within_right]
  intro i
  simpa only [Pi.add_apply, growth, gl, gr] using short_of_mem room _ high i

theorem lower_sum (room : 2 ≤ N) (A : Density 3 N 2) (low : ∀ i, Lower (A i)) :
    assemble room A ∈ rangeLE (Fin 3) .periodic N 1 := by
  change (∑ i, Op.embed (shift i room) (A i)) ∈ _
  apply Submodule.sum_mem
  intro i _
  obtain ⟨X,Y,eq⟩ := low i
  rw [eq, Op.embed_add, embed_site, embed_site]
  exact Submodule.add_mem _ (site_mem_rangeLE_one _ _ _) (site_mem_rangeLE_one _ _ _)

theorem constant_ring (room : 0 < N) (f : Fin N → ℂ) (next : ∀ i, f (offset i 1) = f i) :
    ∃ c, ∀ i, f i = c := by
  refine ⟨f ⟨0,room⟩, ?_⟩
  rintro ⟨n,hn⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < N := by omega
    have e : offset (⟨n,h⟩ : Fin N) 1 = ⟨n + 1,hn⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hn
    rw [← e, next, ih h]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
