module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinScale
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability.Directed
import Mathlib.Tactic.Module

/-!
# Endpoint probes for oriented conversion

The two endpoints need independent access to the four units.
A fifth probe at the second end can contain other components.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section


structure Moves (h : Bond) : Prop where
  read : ∀ i, Access h (arrow i)

structure Both (h : Bond) : Prop where
  left : Moves h
  right : Moves (mirror h)
  ne : cut (mirror h) 0 0 0 0 ≠ cut (mirror h) 0 0 2 2

theorem Moves.detects {h : Bond} (span : Moves h)
    (X : Site) (cm : ∀ i j, ⁅cut h i j, X⁆ = 0) : Scalar X := by
  apply Motzkin.detects
  intro n
  obtain ⟨U,u⟩ := span.read n h
  have e := u 0 X (fun i j => by rw [Link, lie_zero, cm])
  unfold Link at e
  exact e.symm.trans (lie_zero _)

theorem Moves.right_inj {h : Bond} (span : Moves h)
    {u : Bond} (hu : Lower (h - u)) (X : Site) (tr : X.trace = 0)
    (cm : Commute u (Op.site X 1)) : X = 0 := by
  apply Scalar.trace_eq_zero _ tr
  apply span.detects
  intro i j
  have e := (hu.scalar i j).lie X
  rwa [cut_sub, sub_lie, cut_commutes X cm, sub_zero] at e

theorem Moves.not_lower {h : Bond} (span : Moves h) : ¬ Lower h := by
  intro low
  let M : Site := Matrix.single 0 1 1
  obtain ⟨c,e⟩ := span.detects M (fun i j => (low.scalar i j).lie M)
  have t := congrFun (congrFun e 0) 1
  simp [M] at t

theorem Moves.unique_scale {h : Bond} (span : Moves h)
    {A : Bond} {a b : ℂ} (ha : Lower (A - a • h)) (hb : Lower (A - b • h)) : a = b := by
  by_contra bad
  have low := (hb.sub ha).smul (a - b)⁻¹
  have e : (A - b • h) - (A - a • h) = (a - b) • h := by rw [sub_smul]; abel
  rw [e, inv_smul_smul₀ (sub_ne_zero.mpr bad)] at low
  exact span.not_lower low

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

theorem adjacent (span : Both h) (A B : Bond) (low : Short (growth h A B)) :
    ∃ c : ℂ, Lower (A - c • h) ∧ Lower (B - c • h) := by
  have eq := Results.SpinOneNearestNeighbor.HokkyoNonintegrability.AxialTR.cut_link A B low
  choose U hu using fun i => span.left.read i A
  choose V hv using fun i => span.right.read i (mirror B)
  have test i j : Link (arrow i) (U i) (arrow j) (V j) :=
    hu i _ _ fun k l => (hv j _ _ fun m n => (eq k l m n).swap).swap
  obtain ⟨c,u⟩ := fixes U V test _ (cut (mirror B) 0 0) span.ne
    (fun t => hu t _ _ fun i j => eq i j 0 0)
  have z (k l : Fin 3) : Scalar (cut (mirror B) k l - c • cut (mirror h) k l) :=
    detects _ fun t => (hu t _ _ fun i j => eq i j k l).propagate (u t)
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

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin
