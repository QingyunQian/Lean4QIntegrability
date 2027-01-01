module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperPolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The interaction cubic by two diagonal clock characters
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

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix

def middle (f : Site → ℂ) : TL.Triple :=
  Matrix.diagonal (fun s => f (s 1))

theorem mark (f : Site → ℂ) (i j k : Site) :
    middle f *ᵥ ket i j k = f j • ket i j k := by
  funext s
  rw [middle, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · rw [h.2.1]
  · simp

structure Relations (f : Site → ℂ) (w y a z : ℂ) : Prop where
  l : ∀ j, b * (f j - f (down j)) = f j * w
  r : ∀ j, c * (f j - f (up j)) = f j * y
  s : ∀ j, b * (f j - f (up j)) = f j * a
  t : ∀ j, c * (f j - f (down j)) = f j * z

theorem phase {f : Site → ℂ} {w y a z : ℂ} (h : Relations f w y a z) :
    ⁅block, middle f⁆ =
      (leftBond (cycle 0 w y) + rightBond (cycle 0 a z)) * middle f := by
  apply Columns.triple_ext
  intro i j k
  simp only [Ring.lie_def, block, K, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, mark, Clock.left, Clock.right, act,
    zero_smul, zero_add]
  simp only [smul_add, smul_smul, ← h.l, ← h.r, ← h.s, ← h.t]
  module

def fp : Site → ℂ := ![1, (-1 + 3 * x) / 2, (-1 - 3 * x) / 2]
def fm : Site → ℂ := ![1, (-1 - 3 * x) / 2, (-1 + 3 * x) / 2]

theorem phase_plus : ⁅block, middle fp⁆ = plus * middle fp := by
  apply phase
  constructor <;> intro j <;> fin_cases j <;>
    simp [fp, up, down, b, c, p, q] <;> ring_nf <;> rw [xsq] <;> ring

theorem phase_minus : ⁅block, middle fm⁆ = minus * middle fm := by
  apply phase
  constructor <;> intro j <;> fin_cases j <;>
    simp [fm, up, down, b, c, p, q] <;> ring_nf <;> rw [xsq] <;> ring

theorem field_split : middle weight = (x / 3) • (middle fp - middle fm) := by
  ext s t
  simp only [middle, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
  split
  · generalize s 1 = j
    fin_cases j <;> simp [weight, fp, fm] <;> ring_nf <;> rw [xsq] <;> ring
  · simp

private theorem cubic_of {P Z : TL.Triple} (eq : ⁅block, Z⁆ = P * Z)
    (c : Commute block P) (e : P * (P * P) = P) : Cubic block Z := by
  have pull (A : TL.Triple) : ⁅block, P * A⁆ = P * ⁅block, A⁆ := by
    rw [Ring.lie_def, Ring.lie_def, c.left_comm, mul_sub, mul_assoc]
  rw [Cubic, eq, pull, eq, pull, pull, eq, ← mul_assoc, ← mul_assoc,
    mul_assoc P P P, e]

theorem interaction_cubic : Cubic block (middle weight) := by
  have a : Cubic block (middle fp) := cubic_of phase_plus (coupled _ _ _ _) plus_cubed
  have d : Cubic block (middle fm) := cubic_of phase_minus (coupled _ _ _ _) minus_cubed
  rw [Cubic, field_split]
  unfold Cubic at a d
  simp only [lie_smul, lie_sub, a, d]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
