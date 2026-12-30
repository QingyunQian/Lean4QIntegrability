module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Growth
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Endpoint
import Mathlib.Tactic.Module

/-!
# Uniqueness of the leading two-site part

The argument also covers operators with arbitrary position dependence.
Local rigidity gives equality of two consecutive scale factors, and a
single turn around the ring gives one scale for all starts.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Chain (offset translationSum rangeLE)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings FiniteReduction
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

theorem Lower.sub {A B : Bond} (a : Lower A) (b : Lower B) : Lower (A - B) := by
  obtain ⟨X,Y,rfl⟩ := a
  obtain ⟨U,V,rfl⟩ := b
  refine ⟨X - U, Y - V, ?_⟩
  change siteMap 0 X + siteMap 1 Y - (siteMap 0 U + siteMap 1 V) =
    siteMap 0 (X - U) + siteMap 1 (Y - V)
  rw [map_sub, map_sub]
  abel

theorem Lower.smul {A : Bond} (a : Lower A) (s : ℂ) : Lower (s • A) := by
  obtain ⟨X,Y,rfl⟩ := a
  refine ⟨s • X, s • Y, ?_⟩
  change s • (siteMap 0 X + siteMap 1 Y) = siteMap 0 (s • X) + siteMap 1 (s • Y)
  rw [map_smul, map_smul, smul_add]

theorem Spanning.not_lower {h : Bond} {G : Frame} (span : Spanning h G) : ¬ Lower h := by
  intro low
  let M : Site := Matrix.single 0 1 1
  obtain ⟨c,e⟩ := span.detects M (fun i j => (low.scalar i j).lie M)
  have t := congrFun (congrFun e 0) 1
  simp [M] at t

theorem Spanning.unique_scale {h : Bond} {G : Frame} (span : Spanning h G)
    {A : Bond} {a b : ℂ} (ha : Lower (A - a • h)) (hb : Lower (A - b • h)) : a = b := by
  by_contra bad
  have low := (hb.sub ha).smul (a - b)⁻¹
  have e : (A - b • h) - (A - a • h) = (a - b) • h := by rw [sub_smul]; abel
  rw [e, inv_smul_smul₀ (sub_ne_zero.mpr bad)] at low
  exact span.not_lower low

variable {h : Bond} {G : Frame} {N : ℕ}

theorem two_test (sym : mirror h = h) (span : Spanning h G) (room : 6 ≤ N)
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
  choose f hf using fun i => neighbor sym span _ _ (eq i)
  obtain ⟨c,e⟩ := constant_ring (by omega : 0 < N) f
    (fun i => span.unique_scale (hf _).1 (hf i).2)
  refine ⟨c, ?_⟩
  change assemble two A - c • assemble two (fun _ => h) ∈ _
  rw [← map_smul, ← map_sub]
  apply lower_sum
  intro i
  change Lower (A i - c • h)
  rw [← e i]
  exact (hf i).1

theorem unique (sym : mirror h = h) (span : Spanning h G) (room : 6 ≤ N)
    (X : Highest 3 N 0)
    (eq : (physicalExtensions N (by decide : 0 < 3) (strict h) (injective sym span)).right 0 X =
      (physicalExtensions N (by decide : 0 < 3) (strict h) (injective sym span)).left 0 X) :
    ∃ c : ℂ, X = c • top h (by decide : 0 < 3) 0 :=
  base_unique _ _ _ room (two_test sym span room) X eq

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
