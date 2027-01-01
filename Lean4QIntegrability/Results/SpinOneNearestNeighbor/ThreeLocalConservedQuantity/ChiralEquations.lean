module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralPotential
import Mathlib.Tactic.Module

/-!
# Exact global commutator cancellation for every sufficiently long ring
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)
open Super (front_left back_right tail_right front_push back_push interchange off map_br
  back init shift_left shift_right total comm_total plus_total neg_total zero_total scalar_total)
open Super (front_zero)

variable (b c : ℂ) (f : Site → ℂ) {N : ℕ} {a d k : ℂ}

def current (a d : ℂ) (sz : 2 ≤ N) :=
  charge (A f sz) (B b c sz) (D b c f sz) (E f sz) (F b c sz) a d (b * c)

variable (room : 4 ≤ N)
include room

local notation "A₀" => A f (by omega : 2 ≤ N)
local notation "B₀" => B b c (by omega : 2 ≤ N)
local notation "D₀" => D b c f (by omega : 2 ≤ N)
local notation "E₀" => E f (by omega : 2 ≤ N)
local notation "F₀" => F b c (by omega : 2 ≤ N)

theorem first_cubic (u : Roots f a d) :
    ⁅A₀, ⁅A₀, ⁅A₀, B₀⁆⁆⁆ + (9 * a) • (⁅A₀, D₀⁆ - ⁅E₀, B₀⁆) = (27 * d) • ⁅A₀, B₀⁆ := by
  have fit : 3 ≤ N := by omega
  rw [E, B, D, field_global f fit, field_global f fit, field_global f fit, field_global f fit,
    field_global _ fit, field_sq, ← sub_total, ← scalar_total, ← plus_total, ← scalar_total]
  exact congrArg (total (by omega : 2 ≤ N)) (on_pairs (field_cubic u b c) (adjacentV _ _ _ _))

theorem second_cubic (u : Roots f a d) (v : Dual b c a k) :
    ⁅B₀, ⁅B₀, ⁅B₀, A₀⁆⁆⁆ + (9 * a) • (⁅B₀, D₀⁆ - ⁅F₀, A₀⁆) = (27 * (b * c)) • ⁅B₀, A₀⁆ := by
  have fit : 3 ≤ N := by omega
  have w := inside_weight b c f
  have x := inside_block b c
  rw [← dual_density b c f fit, ← dual_square b c f fit, ← mid_total f fit,
    interaction_global b c room w, interaction_global b c room (x.bracket w),
    interaction_global b c room (x.bracket (x.bracket w)), interaction_global b c room
    (inside_symm b c f), ← sub_total, ← scalar_total, ← plus_total, ← scalar_total]
  exact congrArg (total fit) (on_pairs (dual_cubic v f u.center) (adjacent b c))

theorem global_commute (u : Roots f a d) (v : Dual b c a k) :
    Commute (A₀+B₀) (current b c f a d (by omega : 2 ≤ N)) :=
  conserved (first_cubic b c f room u) (second_cubic b c f room u v)
    (commute_ae f (by omega)) (commute_bf b c room)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
