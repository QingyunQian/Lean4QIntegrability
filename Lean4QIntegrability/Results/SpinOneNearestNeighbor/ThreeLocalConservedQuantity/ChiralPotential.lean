module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralInside
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# One two-site correction and its dual description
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

variable (b c : ℂ) (f : Site → ℂ) {N : ℕ}

def D (sz : 2 ≤ N) := total sz (symm (h f) (K b c))
def E (sz : 2 ≤ N) := A (fun i => (f i) ^ 2) sz
def F (sz : 2 ≤ N) := total sz (K b c * K b c)

theorem adjacentV (f g : Site → ℂ) (i j : Fin 2) : Commute (V f i) (V g j) := by
  rw [pot, pot]
  change _ * _ = _ * _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext; simp [mul_comm]

theorem embed_symm {m n : ℕ} (p : Endo m →+* Endo n) (X Y : Endo m) :
    p (symm X Y) = symm (p X) (p Y) := by
  rw [symm, symm, map_add, map_mul, map_mul]

theorem dual_density (room : 3 ≤ N) :
    total room (symm (block b c) (middle f)) = D b c f (by omega : 2 ≤ N) := by
  have l : symm (leftBond (K b c)) (middle f) = leftBond (symm (V f 1) (K b c)) := by
    rw [mid_left, ← front_left, ← front_left, ← front_left, embed_symm, symm_swap]
  have r : symm (rightBond (K b c)) (middle f) = rightBond (symm (V f 0) (K b c)) := by
    rw [mid_right, ← back_right, ← back_right, ← back_right, embed_symm, symm_swap]
  rw [block, symm_left, l, r, plus_total, shift_left, shift_right,
    D, h, symm_left, plus_total, add_comm]

def block_sq := leftBond (K b c) * leftBond (K b c) + rightBond (K b c) * rightBond (K b c)

theorem dual_square (room : 3 ≤ N) :
    total room ⁅block_sq b c, middle f⁆ =
      ⁅F b c (by omega : 2 ≤ N), A f (by omega : 2 ≤ N)⁆ := by
  have l : ⁅leftBond (K b c) * leftBond (K b c), middle f⁆ =
      leftBond ⁅K b c * K b c, V f 1⁆ := by
    rw [mid_left, ← front_left, ← front_left, ← front_left, map_br, map_mul]
  have r : ⁅rightBond (K b c) * rightBond (K b c), middle f⁆ =
      rightBond ⁅K b c * K b c, V f 0⁆ := by
    rw [mid_right, ← back_right, ← back_right, ← back_right, map_br, map_mul]
  rw [block_sq, add_lie, l, r, plus_total, shift_left, shift_right, F, neg_comm (A f _) (total _ _), field_global f room,
    neg_comm (K b c * K b c) (h f), neg_total, neg_neg, h, lie_add, plus_total, add_comm]

theorem field_sq : h (fun j => (f j) ^ 2) = V f 0 * V f 0 + V f 1 * V f 1 := by
  rw [h, sqV, sqV]

theorem commute_ae (room : 3 ≤ N) :
    Commute (A f (by omega : 2 ≤ N)) (E f (by omega : 2 ≤ N)) := by
  apply commute_iff_lie_eq.mpr
  rw [E, show A (fun j => (f j) ^ 2) (by omega : 2 ≤ N) = total _ _ from rfl, field_global f room, h,
    add_lie, (adjacentV _ _ _ _).lie_eq, (adjacentV _ _ _ _).lie_eq, add_zero, zero_total]

theorem commute_bf (room : 4 ≤ N) :
    Commute (B b c (by omega : 2 ≤ N)) (F b c (by omega : 2 ≤ N)) := by
  have e : F b c (by omega : 2 ≤ N) =
      total (by omega : 3 ≤ N) (leftBond (K b c) * leftBond (K b c)) := by
    rw [← front_left, ← map_mul, front_left, shift_left]; rfl
  have u : Commute (block b c) (leftBond (K b c)) :=
    (Commute.refl _).add_left (adjacent b c).symm
  apply commute_iff_lie_eq.mpr
  rw [e, interaction_global b c room ((inside_L b c).mul (inside_L b c)),
    (u.mul_right u).lie_eq, zero_total]

theorem inside_symm : Inside b c (symm (block b c) (middle f)) :=
  ((inside_block b c).mul (inside_weight b c f)).add ((inside_weight b c f).mul (inside_block b c))

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
