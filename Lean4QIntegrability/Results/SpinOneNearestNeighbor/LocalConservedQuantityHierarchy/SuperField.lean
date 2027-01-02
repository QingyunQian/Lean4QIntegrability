module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperCubic
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Field commutators and translation of the generator
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition
  (translationSum_within_one translationSum_within_zero translationSum_add translationSum_smul)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)
open Chain (translationSum)

def total {m N : ℕ} (fit : m ≤ N) (X : Endo m) : Endo N :=
  translationSum .periodic fit X

variable {N : ℕ}

theorem plus_total {m : ℕ} (fit : m ≤ N) (X Y : Endo m) :
    total fit (X + Y) = total fit X + total fit Y := translationSum_add fit X Y

theorem scalar_total {m : ℕ} (fit : m ≤ N) (a : ℂ) (X : Endo m) :
    total fit (a • X) = a • total fit X := translationSum_smul fit _ _

theorem neg_total {m : ℕ} (fit : m ≤ N) (X : Endo m) :
    total fit (-X) = -total fit X := by
  rw [← neg_one_smul ℂ X, scalar_total, neg_one_smul]

theorem zero_total {m : ℕ} (fit : m ≤ N) : total fit 0 = 0 := by
  simp [total, translationSum]

theorem comm_total {m : ℕ} (room : m + 2 ≤ N) (A : Bond) (X : Endo (m + 1)) :
    ⁅total (by omega : 2 ≤ N) A, total (by omega : m + 1 ≤ N) X⁆ =
      total room (growLeft A X - growRight A X) +
      total (by omega : m + 1 ≤ N) (internalBracket A X) :=
  hamiltonian_lie_assemble room A (fun _ => X)

theorem shift_left (room : 3 ≤ N) (X : Bond) :
    total room (leftBond X) = total (by omega : 2 ≤ N) X := by
  rw [← front_left]
  exact translationSum_within_zero room X

theorem shift_right (room : 3 ≤ N) (X : Bond) :
    total room (rightBond X) = total (by omega : 2 ≤ N) X := by
  rw [← tail_right]
  exact translationSum_within_one room X

theorem same_sites (room : 3 ≤ N) :
    total (by omega : 2 ≤ N) (V 1) = total (by omega : 2 ≤ N) (V 0) := by
  rw [← shift_left room, overlap, shift_right]

abbrev A (sz : 2 ≤ N) := total sz (V 0)
abbrev B (sz : 2 ≤ N) := total sz K

theorem field_global (room : 3 ≤ N) (X : Bond) :
    ⁅A (by omega : 2 ≤ N), total (by omega : 2 ≤ N) X⁆ =
      total (by omega : 2 ≤ N) ⁅h, X⁆ := by
  have l : growLeft (V 0) X = 0 := (skip 1 X).lie_eq
  have r : growRight (V 0) X = leftBond ⁅X, V 1⁆ := by
    change ⁅front 1 X, back 1 (V 0)⁆ = _
    rw [back_right, ← overlap, ← front_left, ← front_left, map_br]
  have z : internalBracket (V 0) X = ⁅V 0, X⁆ := by
    rw [internalBracket, Fin.sum_univ_one]
    change ⁅front 0 (V 0), X⁆ = _
    rw [front_zero]
  rw [A, comm_total (m := 1) room, l, r, z, zero_sub, neg_total, shift_left, h,
    add_lie, plus_total, neg_comm (V 1) X, neg_total, neg_neg, add_comm]

theorem dg_first (room : 3 ≤ N) : Cubic (A (by omega : 2 ≤ N)) (B (by omega : 2 ≤ N)) := by
  rw [Cubic, B, field_global room, field_global room, field_global room, show ⁅h, ⁅h, ⁅h, K⁆⁆⁆ = _ from field_cubic]

theorem density (room : 3 ≤ N) :
    ⁅B (by omega : 2 ≤ N), A (by omega : 2 ≤ N)⁆ = total (by omega : 2 ≤ N) g := by
  rw [neg_comm, B, field_global room, g, neg_comm h K, neg_total]

theorem mid_left : middle weight = leftBond (V 1) := by
  rw [← front_left]
  change _ = Op.embed (within 0 _) (Op.site field 1)
  rw [embed_site]
  change middle weight = Op.site field (1 : Fin 3)
  ext s t
  have same : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨u, v, w⟩; funext i; fin_cases i <;> assumption
  simp [middle, Op.site, field, Op.tensor_apply, Fin.prod_univ_three, Matrix.diagonal_apply,
    Matrix.one_apply, same]
  split_ifs <;> simp_all

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
