module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralGeometry
import Mathlib.Tactic.FinCases

/-!
# Reducing powers of the interaction commutator to one three-site window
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

def Inside (b c : ℂ) (X : TL.Triple) :=
  Commute (front 2 (K b c)) (tail 3 X) ∧ Commute (init 3 X) (back 2 (K b c))

variable {b c : ℂ} {X Y : TL.Triple}

theorem Inside.mul (l : Inside b c X) (r : Inside b c Y) : Inside b c (X * Y) := by
  unfold Inside
  rw [map_mul, map_mul]
  exact ⟨l.1.mul_right r.1, l.2.mul_left r.2⟩

theorem Inside.add (l : Inside b c X) (r : Inside b c Y) : Inside b c (X + Y) := by
  unfold Inside
  rw [map_add, map_add]
  exact ⟨l.1.add_right r.1, l.2.add_left r.2⟩

theorem Inside.bracket (l : Inside b c X) (r : Inside b c Y) : Inside b c ⁅X, Y⁆ := by
  unfold Inside
  rw [Ring.lie_def, map_sub, map_sub]
  exact ⟨(l.mul r).1.sub_right (r.mul l).1, (l.mul r).2.sub_left (r.mul l).2⟩

variable (b c) (f : Site → ℂ)

theorem inside_L : Inside b c (leftBond (K b c)) := by
  unfold Inside
  rw [← front_left, front_push]
  exact ⟨left_adj b c 1, off _ _ 0⟩

theorem inside_R : Inside b c (rightBond (K b c)) := by
  unfold Inside
  rw [← back_right, back_push]
  exact ⟨off _ _ 0, right_adj b c 1⟩

theorem inside_block : Inside b c (block b c) := (inside_L b c).add (inside_R b c)

theorem inside_weight : Inside b c (middle f) := by
  unfold Inside
  rw [mid_left, ← front_left, front_push]
  have a : Commute (front 2 (K b c)) (tail 3 (front 1 (V f 1))) := by
    rw [on_next f 0]
    exact Train.commute_tail _ _
  refine ⟨a, ?_⟩
  change Commute (Op.embed (within 0 _) (Op.site (field f) 1)) (Op.embed (within 2 _) (K b c))
  rw [embed_site]
  exact commute_site_embed _ _ _ (by decide)

theorem internal (X : TL.Triple) : internalBracket (K b c) X = ⁅block b c, X⁆ := by
  rw [internalBracket, Fin.sum_univ_two, block, add_lie]
  change ⁅front 1 (K b c), X⁆ + ⁅back 1 (K b c), X⁆ = _
  rw [front_left, back_right]

variable {N : ℕ} (room : 4 ≤ N)

include room

theorem interaction_global {X : TL.Triple} (u : Inside b c X) :
    ⁅B b c (by omega : 2 ≤ N), total (by omega : 3 ≤ N) X⁆ =
      total (by omega : 3 ≤ N) ⁅block b c, X⁆ := by
  have l : growLeft (K b c) X = 0 := u.1.lie_eq
  have r : growRight (K b c) X = 0 := u.2.lie_eq
  rw [B, comm_total (m := 2) room, l, r, sub_zero, zero_total, zero_add, internal]

theorem second :
    ⁅B b c (by omega : 2 ≤ N), ⁅B b c (by omega : 2 ≤ N), A f (by omega : 2 ≤ N)⁆⁆ =
      total (by omega : 3 ≤ N) ⁅block b c, ⁅block b c, middle f⁆⁆ := by
  rw [← mid_total f (by omega : 3 ≤ N), interaction_global b c room (inside_weight b c f),
    interaction_global b c room ((inside_block b c).bracket (inside_weight b c f))]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
