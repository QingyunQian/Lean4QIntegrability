module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralGap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# A conserved charge from two corrected cubic relations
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

variable {n : ℕ}

def symm (X Y : Endo n) := X * Y + Y * X

theorem symm_swap (X Y : Endo n) : symm X Y = symm Y X := add_comm _ _

theorem symm_left (X Y Z : Endo n) : symm (X + Y) Z = symm X Z + symm Y Z := by
  simp only [symm, add_mul, mul_add]
  abel

theorem symm_bracket (X Y Z : Endo n) (c : Commute X Y) :
    ⁅X + Y, symm (X + Y) Z⁆ - ⁅X * X + Y * Y, Z⁆ = (2 : ℂ) • ⁅X * Y, Z⁆ := by
  have r : ⁅X + Y, symm (X + Y) Z⁆ = ⁅(X + Y) * (X + Y), Z⁆ := by
    simp only [Ring.lie_def, symm]
    noncomm_ring
  rw [r, add_mul, mul_add, mul_add, c.symm.eq, add_lie, add_lie, add_lie, add_lie]
  module

theorem on_pairs {X Y Z : Endo n} {a d : ℂ}
    (e : Reduced (X + Y) (X * Y) Z a d) (c : Commute X Y) :
    ⁅X + Y, ⁅X + Y, ⁅X + Y, Z⁆⁆⁆ + (9 * a) •
      (⁅X + Y, symm (X + Y) Z⁆ - ⁅X * X + Y * Y, Z⁆) = (27 * d) • ⁅X + Y, Z⁆ := by
  rw [symm_bracket _ _ _ c, smul_smul, show 9 * a * 2 = 18 * a by ring]
  exact e

def charge (A B D E F : Endo n) (a d g : ℂ) :=
  ⁅A, ⁅A, B⁆⁆ + ⁅B, ⁅B, A⁆⁆ + (27 * d) • A + (27 * g) • B + (9 * a) • (D + E + F)

theorem conserved {A B D E F : Endo n} {a d g : ℂ}
    (l : ⁅A, ⁅A, ⁅A, B⁆⁆⁆ + (9 * a) • (⁅A, D⁆ - ⁅E, B⁆) = (27 * d) • ⁅A, B⁆)
    (r : ⁅B, ⁅B, ⁅B, A⁆⁆⁆ + (9 * a) • (⁅B, D⁆ - ⁅F, A⁆) = (27 * g) • ⁅B, A⁆)
    (ae : Commute A E) (bf : Commute B F) :
    Commute (A + B) (charge A B D E F a d g) := by
  have jac : ⁅A, ⁅B, ⁅B, A⁆⁆⁆ = -⁅B, ⁅A, ⁅A, B⁆⁆⁆ := by
    rw [neg_comm A B, lie_neg, lie_neg, leibniz_lie A B, lie_self, zero_add]
  apply commute_iff_lie_eq.mpr
  simp only [charge, add_lie, lie_add, lie_smul, ae.lie_eq, bf.lie_eq, jac, lie_self,
    eq_sub_iff_add_eq.mpr l, eq_sub_iff_add_eq.mpr r]
  rw [neg_comm B A, neg_comm E B, neg_comm F A]
  module

theorem selfadjoint {A B D E F : Endo n} {a d g : ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hd : D.IsHermitian) (he : E.IsHermitian) (hf : F.IsHermitian)
    (sa : star a = a) (sd : star d = d) (sg : star g = g) :
    (charge A B D E F a d g).IsHermitian := by
  have ad {U V : Endo n} (u : U.IsHermitian) (v : V.IsHermitian) :
      (⁅U, ⁅U, V⁆⁆).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, u.eq, v.eq]
    noncomm_ring
  simp only [charge, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (ad ha hb).eq, (ad hb ha).eq, ha.eq, hb.eq, hd.eq, he.eq, hf.eq,
    star_mul, sa, sd, sg, star_ofNat]
  simp [mul_comm]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
