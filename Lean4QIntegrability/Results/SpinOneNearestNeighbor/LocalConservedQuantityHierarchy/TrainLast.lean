module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRange
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRow
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation

/-!
# A local left factor for a marked periodic row

Up through order k there are k+2 sites available, so the transported
coefficient acts entirely on physical indices before the closure.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Subwindow (within)

def anchor (m k : ℕ) : Fin (m + 1) := ⟨m + 1 - (k + 2), by omega⟩

def lastDensity (B D : Series 2) (m k : ℕ) : Endo (m + 1) :=
  if h : k + 2 ≤ m + 1 then Op.embed (Chain.shift (anchor m k) h) (density B D k) else 0

variable {B : Series 2} (reg : coeff 0 B = 1) (D : Series 2)

include reg in
theorem localized (k m : ℕ) (fit : k ≤ m) :
    coeff k (transport B D m) =
      Op.embed (within (m - k) (by omega : m - k + (k + 2) ≤ m + 2)) (density B D k) := by
  induction m, fit using Nat.le_induction with
  | base =>
    symm
    apply Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.embed_eq_self
    intro i
    exact Fin.ext (by change k - k + i.val = i.val; omega)
  | succ m le ih =>
    rw [stable reg D k m le, ih]
    change Op.embed (within 1 _) (Op.embed _ _) = _
    rw [Op.embed_embed]
    congr 1
    ext i
    change 1 + (m - k + i.val) = m + 1 - k + i.val
    omega

include reg in
theorem last_factor (k m : ℕ) (fit : k + 2 ≤ m + 1) :
    coeff k (transport B D m) = tail (m + 1) (lastDensity B D m k) := by
  rw [localized reg D k m (by omega), lastDensity, dite_eq_left fit]
  change _ = Op.embed (within 1 _) (Op.embed _ _)
  rw [Op.embed_embed]
  congr 1
  ext i
  change m - k + i.val = 1 + ((m + 1 - (k + 2) + i.val) % (m + 1))
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem inserted_local (P Q : Gate) (regular : coeff 0 (series P) = 1)
    (m k : ℕ) (fit : k + 2 ≤ m + 1) :
    inserted P Q m k = ∑ p ∈ Finset.antidiagonal k,
      lastDensity (series P) (series Q) m p.1 * inserted P P m p.2 := by
  rw [inserted_eq, ← transport_mul regular (series Q) m, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  rw [last_factor regular (series Q) p.1 m (by omega), close_mul, inserted_eq]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
