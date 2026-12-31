module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Averaging
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.SplitBond
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas

/-!
# From a local obstruction to all finite ranges

The range test is uniform in the choice of charge. For a requested
range k ≥ 3, the reduction is valid when N ≥ 2(k+1).
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.NoHigherLocalCharges (Applicable IsInteractionRange Satisfies)
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings FiniteReduction
open Chain (translationSum rangeLE)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

theorem applicable (p : Parameters) : Applicable (periodic.family p) := by
  refine ⟨show 2 ≤ 3 by decide, fun k => ⟨max k 2, show 2 ≤ max k 2 from le_max_right _ _, le_max_left _ _⟩,
    fun N _ => hamiltonian_isHermitian .periodic p N, 2, 2, ?_⟩
  intro N hn two
  rw [← (splitBond_generates p).2 N hn two]
  exact Chain.translationSum_mem_rangeLE two le_rfl _

variable {h : Bond} {G : Frame} {N : ℕ}

theorem range_two (p : Parameters) (gen : IsBondDensity (periodic.family p) h)
    (sym : mirror h = h) (span : Spanning h G) : IsInteractionRange (periodic.family p) 2 := by
  refine ⟨⟨2, fun N hN h₂ => ?_⟩, ?_⟩
  · rw [← gen.2 N hN h₂]
    exact Chain.translationSum_mem_rangeLE h₂ le_rfl _
  · rintro t ⟨B,bound⟩
    by_contra! small
    let n := max B 3
    have hn : n ∈ (periodic.family p).sizes := show 2 ≤ max B 3 by omega
    have large : 3 ≤ n := le_max_right _ _
    have one := Chain.rangeLE_mono (by omega : t ≤ 1) (bound n hn (le_max_left _ _))
    rw [← gen.2 n hn (by omega)] at one
    exact periodic_bond_sum_not_range_one (by decide : 0 < 3)
      (density_not_range_one (by decide : 2 ≤ 3) (strict h) (injective sym span)) large one

theorem descend (sym : mirror h = h) (span : Spanning h G) (obs : Obstructed h)
    (n : ℕ) (room : 2 * (n + 3) ≤ N) (Q : Op (Fin 3) (Fin N))
    (localQ : Q ∈ rangeLE (Fin 3) .periodic N (n + 2))
    (conserved : ⁅translationSum .periodic (by omega : 2 ≤ N) h, Q⁆ = 0) :
    Q ∈ rangeLE (Fin 3) .periodic N 2 := by
  induction n with
  | zero => exact localQ
  | succ n ih =>
    have six : 6 ≤ N := by omega
    refine ih (by omega) ?_ conserved
    exact conserved_drop (by decide) (strict h) (injective sym span) n room
      (unique sym span six) (nonzero_base sym span obs six) Q localQ conserved

theorem no_higher (p : Parameters) (gen : IsBondDensity (periodic.family p) h)
    (sym : mirror h = h) (span : Spanning h G) (obs : Obstructed h) :
    Satisfies (periodic.family p) := by
  refine ⟨2, range_two p gen sym span, ?_⟩
  intro k hk
  refine ⟨2 * (k + 1), ?_⟩
  intro N hN room
  change ∀ Q : Op (Fin 3) (Fin N), Chain.IsLocalCharge .periodic k
    (hamiltonian .periodic p N) Q → Q ∈ rangeLE (Fin 3) .periodic N 2
  intro Q charge
  have eq : translationSum .periodic (by omega : 2 ≤ N) h = hamiltonian .periodic p N :=
    gen.2 N hN _
  refine descend sym span obs (k - 2) (by omega) Q ?_ ?_
  · rw [Nat.sub_add_cancel (by omega : 2 ≤ k)]
    exact charge.1
  · rw [eq]
    exact charge.2.lie_eq

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
