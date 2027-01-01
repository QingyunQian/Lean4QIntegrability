module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralScalar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The deformed cubic relation in a pair of commuting clocks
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

variable {b c a k : ℂ} {L R E F Z : TL.Triple}

theorem two_gaps (l : Gap b c a k L E) (r : Gap b c a (-k) R F)
    (ef : Commute E F) :
    (E + F) * ((E + F) * (E + F)) + (18 * a) • (L * F + E * R - E * F) = (27 * b * c) • (E + F) := by
  have e : E * (E * F) = (6 * b * c) • F + k • (E * F) -
      (3 * a) • ((2 : ℂ) • (L * F) - E * F) := by
    rw [← mul_assoc, l.square, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul]
  have f : F * (E * F) = (6 * b * c) • E + (-k) • (E * F) -
      (3 * a) • ((2 : ℂ) • (E * R) - E * F) := by
    rw [ef.symm.left_comm, r.square, mul_sub, mul_add, mul_smul_comm, mul_smul_comm,
      mul_smul_comm, mul_sub, mul_smul_comm, mul_one]
  have u : F * (E * E) = E * (E * F) := by rw [ef.symm.left_comm, ef.symm.eq]
  have v : E * (F * F) = F * (E * F) := ef.left_comm _
  simp only [add_mul, mul_add, ef.symm.eq, l.cube, r.cube, u, v, e, f]
  module

def Reduced {n : ℕ} (A C Y : Endo n) (a d : ℂ) : Prop :=
  ⁅A, ⁅A, ⁅A, Y⁆⁆⁆ + (18 * a) • ⁅C, Y⁆ = (27 * d) • ⁅A, Y⁆

theorem corrected (l : Gap b c a k L E) (r : Gap b c a (-k) R F)
    (ef : Commute E F) (er : Commute E R) (lf : Commute L F)
    (le : Commute L E) (rf : Commute R F)
    (z₁ : ⁅L, Z⁆ = E * Z) (z₂ : ⁅R, Z⁆ = F * Z) :
    Reduced (L + R) (L * R) Z a (b * c) := by
  have c₁ : Commute (L + R) (E + F) := (le.add_right lf).add_left (er.symm.add_right rf)
  have pull (A : TL.Triple) : ⁅L + R, (E + F) * A⁆ = (E + F)*⁅L + R, A⁆ := by
    rw [Ring.lie_def, Ring.lie_def, c₁.left_comm, mul_sub, mul_assoc]
  have z : ⁅L + R, Z⁆ = (E + F) * Z := by rw [add_lie, z₁, z₂, add_mul]
  have zr : Z * R = R * Z - F * Z := by rw [← z₂, Ring.lie_def, sub_sub_cancel]
  have zz : ⁅L * R, Z⁆ = (L * F + E * R - E * F) * Z := by
    have eq : ⁅L * R, Z⁆ = L*⁅R, Z⁆ + ⁅L, Z⁆*R := by
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
      abel
    rw [eq, z₂, z₁, mul_assoc E Z R, zr, sub_mul, add_mul, mul_sub]
    simp only [mul_assoc]
    abel
  rw [Reduced, z, pull, z, pull, pull, z, zz]
  have d := congrArg (fun A => A * Z) (two_gaps l r ef)
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (E + F), mul_assoc (E + F)] at d
  rw [mul_assoc (27 : ℂ)] at d
  exact d

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
