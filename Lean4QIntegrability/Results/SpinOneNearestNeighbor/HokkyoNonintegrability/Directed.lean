module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Averaging
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Frames
import Mathlib.Tactic.Module

/-!
# Independent frames at the two endpoints

Reversing a directed bond need not preserve it. A common dipole frame
is enough, even when different combinations of the block entries
are used to recover the frame at the two ends.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.AxialTR

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section


structure Both (h : Bond) : Prop where
  left : Spanning h dipole
  right : Spanning (mirror h) dipole

variable {h : Bond}

theorem Both.injective (span : Both h) :
    HokkyoNonintegrability.InjectiveInteraction (strictPart h) := by
  intro X tr
  refine ⟨fun cm => ?_, span.left.right_inj (lower_strict h) X tr⟩
  have low := (lower_strict h).mirror
  rw [mirror_sub] at low
  apply span.right.right_inj low X tr
  have e := congrArg mirror cm.eq
  rwa [mirror_mul, mirror_mul, mirror_site] at e

theorem cut_link (A B : Bond) (low : Short (growth h A B)) :
    ∀ i j k l, Link (cut h i j) (cut A i j) (cut (mirror h) k l) (cut (mirror B) k l) := by
  unfold growth at low
  obtain ⟨U,V,eq⟩ := low
  have raw (i j k l : Fin 3) :
      ⁅block h i j, block (mirror B) k l⁆ - ⁅block A i j, block (mirror h) k l⁆ =
        (if k = l then block U i j else 0) + (if i = j then block (mirror V) k l else 0) := by
    ext x y
    have e := congrFun (congrFun eq ![i,x,k]) ![j,y,l]
    rw [Matrix.sub_apply, middle, middle, Matrix.add_apply, leftBond_apply, rightBond_apply] at e
    rw [Matrix.sub_apply, e, Matrix.add_apply]
    by_cases a : i = j <;> by_cases b : k = l <;> simp [block, mirror, a, b]
  have first (i j k l : Fin 3) :
      ⁅cut h i j, block (mirror B) k l⁆ - ⁅cut A i j, block (mirror h) k l⁆ =
        (if k = l then cut U i j else 0) := by
    by_cases a : i = j
    · subst j
      simp only [cut, ↓reduceIte, sub_lie]
      rw [sub_sub_sub_comm, raw, raw]
      split <;> simp
    · simp only [cut, ite_eq_right a, sub_zero, raw, add_zero]
  intro i j k l
  rw [Link, eq_comm, ← sub_eq_zero]
  have rhs (X : Bond) : cut X k l = block X k l - if k = l then block X 2 2 else 0 := rfl
  rw [rhs (mirror B), rhs (mirror h)]
  by_cases b : k = l
  · subst l
    rw [ite_eq_left rfl, ite_eq_left rfl, lie_sub, lie_sub, sub_sub_sub_comm, first, first]
    simp
  · rw [ite_eq_right b, ite_eq_right b, sub_zero, sub_zero, first, ite_eq_right b]

theorem adjacent (span : Both h) (A B : Bond) (low : Short (growth h A B)) :
    ∃ c : ℂ, Lower (A - c • h) ∧ Lower (B - c • h) := by
  have eq := cut_link A B low
  choose U hu using fun i => span.left.read i A
  choose V hv using fun i => span.right.read i (mirror B)
  have test i j : Link (dipole i) (U i) (dipole j) (V j) :=
    hu i _ _ fun k l => (hv j _ _ fun m n => (eq k l m n).swap).swap
  obtain ⟨c,u,v⟩ := dipole_rigid.fixes U V test
  have z (k l : Fin 3) : Scalar (cut (mirror B) k l - c • cut (mirror h) k l) :=
    dipole_rigid.detects _
      ((hu 0 _ _ fun i j => eq i j k l).propagate u)
      ((hu 1 _ _ fun i j => eq i j k l).propagate v)
  refine ⟨c, lower_of_cut _ ?_, ?_⟩
  · intro i j
    rw [cut_sub, cut_smul]
    exact span.right.detects _ fun k l => (eq i j k l).swap.propagate (z k l)
  · have m : Lower (mirror (B - c • h)) := by
      apply lower_of_cut
      intro i j
      rw [mirror_sub, mirror_smul, cut_sub, cut_smul]
      exact z i j
    simpa only [mirror_mirror] using m.mirror

open Chain (offset translationSum rangeLE)
open Highest PhysicalStrings FiniteReduction

variable {N : ℕ}

theorem two_test (span : Both h) (room : 6 ≤ N)
    (Q : Op (Fin 3) (Fin N)) (localQ : Q ∈ localSpace 3 N 2)
    (low : ⁅translationSum .periodic (by omega : 2 ≤ N) h, Q⁆ ∈ localSpace 3 N 2) :
    ∃ c : ℂ, Q - c • translationSum .periodic (by omega : 2 ≤ N) h ∈ localSpace 3 N 1 := by
  have two : 2 ≤ N := by omega
  obtain ⟨A, rfl⟩ := (mem_range_iff_assemble (by omega) two _).mp localQ
  have van : translationSum .periodic (by omega : 3 ≤ N) (0 : Triple) = 0 := by
    simp [translationSum]
  have eq (i : Fin N) : Short (growth h (A i) (A (offset i 1))) := by
    have x := growth_of_mem room h A 0 (by rw [van, zero_add]; exact low) i
    rwa [zero_add] at x
  choose f hf using fun i => adjacent span _ _ (eq i)
  obtain ⟨c,e⟩ := constant_ring (by omega : 0 < N) f
    (fun i => span.left.unique_scale (hf _).1 (hf i).2)
  refine ⟨c, ?_⟩
  change assemble two A - c • assemble two (fun _ => h) ∈ _
  rw [← map_smul, ← map_sub]
  apply lower_sum
  intro i
  change Lower (A i - c • h)
  rw [← e i]
  exact (hf i).1

theorem unique (span : Both h) (room : 6 ≤ N)
    (X : Highest 3 N 0)
    (eq : (physicalExtensions N (by decide : 0 < 3) (strict h) (span.injective)).right 0 X =
      (physicalExtensions N (by decide : 0 < 3) (strict h) (span.injective)).left 0 X) :
    ∃ c : ℂ, X = c • top h (by decide : 0 < 3) 0 :=
  base_unique _ _ _ room (two_test span room) X eq


end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.AxialTR
