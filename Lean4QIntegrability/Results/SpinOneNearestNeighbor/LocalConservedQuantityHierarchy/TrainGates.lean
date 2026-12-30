module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-!
# Checked vertices on an open row

Embed the first bond and shift the rest of an operator one site to
the right. Pulling a final insertion to the left of the row uses
only the formal inverse at the regular point.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Subwindow (within)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint)

abbrev Site := Fin 3
abbrev Config (m : ℕ) := Fin m → Site
abbrev Endo (m : ℕ) := Op Site (Fin m)
abbrev Bond := Endo 2
abbrev Series (m : ℕ) := PowerSeries (Endo m)

def emb {m n : ℕ} (e : Fin m ↪ Fin n) : Endo m →+* Endo n where
  toFun := Op.embed e
  map_zero' := Op.embed_zero e
  map_one' := Op.embed_one e
  map_add' := Op.embed_add e
  map_mul' := Op.embed_mul e

def tail (m : ℕ) : Endo m →+* Endo (m+1) :=
  emb (within 1 (by omega))

def front (m : ℕ) : Bond →+* Endo (m+2) :=
  emb (within 0 (by omega))

theorem commute_tail {m : ℕ} (x : Bond) (y : Endo m) :
    Commute (front m x) (tail (m+1) (tail m y)) := by
  change Commute (Op.embed _ x) (Op.embed _ (Op.embed _ y))
  rw [Op.embed_embed]
  apply commute_embed_of_disjoint
  intro i j e
  have k := congrArg Fin.val e
  change 0 + i.val = 1 + (1 + j.val) at k
  omega

/-- A row with last gate D, including the case D = B. -/
def row (B D : Series 2) : (n : ℕ) → Series (n+2)
  | 0 => D
  | n + 1 => PowerSeries.map (front (n+1)) B * PowerSeries.map (tail (n+2)) (row B D n)

/-- The left factor produced when a final gate D replaces B. -/
def transport (B D : Series 2) : (n : ℕ) → Series (n+2)
  | 0 => D * invOfUnit B 1
  | n + 1 => PowerSeries.map (front (n+1)) B *
      PowerSeries.map (tail (n+2)) (transport B D n) *
        PowerSeries.map (front (n+1)) (invOfUnit B 1)

variable {B : Series 2} (reg : coeff 0 B = 1) (D : Series 2)

theorem antizero : Finset.antidiagonal (0 : ℕ) = {(0,0)} := by decide

include reg

theorem transport_step (n : ℕ) :
    transport B D (n+1) * PowerSeries.map (front (n+1)) B =
      PowerSeries.map (front (n+1)) B * PowerSeries.map (tail (n+2)) (transport B D n) := by
  have h : constantCoeff B = (↑(1 : (Endo 2)ˣ) : Endo 2) :=
    (coeff_zero_eq_constantCoeff_apply B).symm.trans reg
  rw [transport, mul_assoc, ← map_mul, invOfUnit_mul B 1 h, map_one, mul_one]

theorem transport_mul (n : ℕ) : transport B D n * row B B n = row B D n := by
  induction n with
  | zero =>
    have h : constantCoeff B = (↑(1 : (Endo 2)ˣ) : Endo 2) :=
      (coeff_zero_eq_constantCoeff_apply B).symm.trans reg
    rw [transport, row, row, mul_assoc, invOfUnit_mul B 1 h, mul_one]
  | succ n ih =>
    rw [row, row, ← mul_assoc, transport_step reg D n, mul_assoc, ← map_mul, ih]

theorem transport_zero : coeff 0 (transport B D 0) = coeff 0 D := by
  have h := congrArg (coeff 0) (transport_mul reg D 0)
  simpa only [row, coeff_mul, antizero, Finset.sum_singleton, reg, mul_one] using h

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
