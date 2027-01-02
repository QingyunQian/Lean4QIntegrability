module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperField
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralField
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralPhase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Embeddings of the two clock generators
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

variable {N : ℕ} (b c : ℂ) (f : Site → ℂ)

theorem on_left (m : ℕ) :
    front m (V f 0) = Op.site (field f) 0 := by
  change Op.embed (within 0 _) (Op.site (field f) 0) = _
  rw [embed_site]; rfl

theorem on_next (m : ℕ) :
    front (m + 1) (V f 1) = tail (m + 2) (front m (V f 0)) := by
  rw [on_left]
  change Op.embed (within 0 _) (Op.site (field f) 1) = Op.embed _ _
  rw [embed_site, embed_site]
  rfl

theorem skip (m : ℕ) (X : Endo (m + 1)) :
    Commute (front m (V f 0)) (tail (m + 1) X) := by
  rw [on_left]
  change Commute _ (Op.embed _ X)
  apply commute_site_embed
  intro j e
  have q := congrArg Fin.val e
  change 1 + j.val = 0 at q
  omega

theorem overlap : leftBond (V f 1) = rightBond (V f 0) := by
  rw [← front_left, ← tail_right, on_next f 0, front_zero]

theorem same_sites (room : 3 ≤ N) :
    total (by omega : 2 ≤ N) (V f 1) = total (by omega : 2 ≤ N) (V f 0) := by
  rw [← shift_left room, overlap, shift_right]

abbrev A (sz : 2 ≤ N) := total sz (V f 0)
abbrev B (sz : 2 ≤ N) := total sz (K b c)

theorem field_global (room : 3 ≤ N) (X : Bond) :
    ⁅A f (by omega : 2 ≤ N), total (by omega : 2 ≤ N) X⁆ =
      total (by omega : 2 ≤ N) ⁅h f, X⁆ := by
  have l : growLeft (V f 0) X = 0 := (skip f 1 X).lie_eq
  have r : growRight (V f 0) X = leftBond ⁅X, V f 1⁆ := by
    change ⁅front 1 X, back 1 (V f 0)⁆ = _
    rw [back_right, ← overlap f, ← front_left, ← front_left, map_br]
  have z : internalBracket (V f 0) X = ⁅V f 0, X⁆ := by
    rw [internalBracket, Fin.sum_univ_one]
    change ⁅front 0 (V f 0), X⁆ = _
    rw [Super.front_zero]
  rw [A, comm_total (m := 1) room, l, r, z, zero_sub, neg_total, shift_left, h,
    add_lie, plus_total, neg_comm (V f 1) X, neg_total, neg_neg, add_comm]

theorem mid_left : middle f = leftBond (V f 1) := by
  rw [← front_left]
  change _ = Op.embed (within 0 _) (Op.site (field f) 1)
  rw [embed_site]
  change middle f = Op.site (field f) (1 : Fin 3)
  ext s t
  have same : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨u, v, w⟩; funext i; fin_cases i <;> assumption
  simp [middle, Op.site, field, Op.tensor_apply, Fin.prod_univ_three, Matrix.diagonal_apply,
    Matrix.one_apply, same]
  split_ifs <;> simp_all

theorem mid_right : middle f = rightBond (V f 0) := (mid_left f).trans (overlap f)
theorem mid_total (room : 3 ≤ N) :
    total room (middle f) = A f (by omega : 2 ≤ N) := by
  rw [mid_right, shift_right]

theorem adjacent : Commute (leftBond (K b c)) (rightBond (K b c)) :=
  Clock.commute _ _ _ _ _ _

theorem left_adj (m : ℕ) :
    Commute (front (m + 1) (K b c)) (tail (m + 2) (front m (K b c))) :=
  Super.glued (adjacent b c) m

theorem right_adj (m : ℕ) :
    Commute (init (m + 2) (back m (K b c))) (back (m + 1) (K b c)) := by
  induction m with
  | zero =>
    have e : back 0 (K b c) = K b c := front_zero _
    rw [e, back_right]
    change Commute (front 1 (K b c)) _
    rw [front_left]
    exact adjacent b c
  | succ m ih =>
    rw [← back_push _ (m + 1), ← back_push _ m, interchange, back_push]
    exact ih.map _

theorem sub_total {m : ℕ} (fit : m ≤ N) (X Y : Endo m) :
    total fit (X - Y) = total fit X - total fit Y := by
  rw [sub_eq_add_neg, plus_total, neg_total, sub_eq_add_neg]

theorem sqV (i : Fin 2) : V (fun j => (f j) ^ 2) i = V f i * V f i := by
  rw [pot, pot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext
  simp [sq]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
