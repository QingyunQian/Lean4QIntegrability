module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainLast
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainDerivative

/-!
# The exact logarithmic derivative recursion below the wraparound order

A regular transfer starts with the cyclic shift. Coefficient comparison
therefore determines each local charge from commuting transfer coefficients.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Subwindow (within)

local notation "sc" => Fin.cons (α := fun _ => Site)
local notation "sn" => Fin.snoc (α := fun _ => Site)


def regular (P : Gate) : Prop := coeff 0 (series P) = 1

theorem dot_zero (P : Gate) : coeff 0 (series (dot P)) = coeff 1 (series P) := by
  ext s t
  simp [series, dot, Polynomial.coeff_derivative]

theorem row_zero (P : Gate) (hp : regular P) (m : ℕ) :
    coeff 0 (row (series P) (series P) m) = 1 := by
  change coeff 0 (series P) = 1 at hp
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [row, coeff_mul, antizero, Finset.sum_singleton]
    simp only [coeff_map, hp, ih, map_one, one_mul]

private theorem closed_configuration {N : ℕ} (s t : Fin (N + 1) → Site) (a : Site) :
    sc a s = sn t a ↔ a = s (Fin.last N) ∧ s ∘ (finRotate (N + 1)).symm = t := by
  conv_lhs => lhs; rw [← Fin.snoc_init_self (sc a s)]
  rw [Fin.snoc_inj, Fin.cons_last]
  by_cases h : a = s (Fin.last N)
  · subst a
    have e : Fin.init (sc (s (Fin.last N)) s) = s ∘ (finRotate (N + 1)).symm := by
      funext i
      obtain ⟨j, rfl⟩ := (finRotate (N + 1)).surjective i
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [finRotate_last]; rfl
      · rw [show finRotate _ k.castSucc = k.succ from finRotate_of_lt k.isLt]; rfl
    simp [e]
  · simp [h, Ne.symm h]


theorem right_inverse (P : Gate) (hp : regular P) (m : ℕ) :
    ∃ U, inserted P P m 0 * U = 1 := by
  rw [inserted_eq, row_zero P hp]
  let r := (finRotate (m + 1)).symm
  have entry (s t : Config (m + 1)) : close (m + 1) 1 s t = if s ∘ r = t then 1 else 0 := by
    change (∑ a : Site, (1 : Endo (m + 2)) (sc a s) (sn t a)) = _
    by_cases h : s ∘ (finRotate (m + 1)).symm = t <;>
      simp [r, Matrix.one_apply, closed_configuration, h]
  refine ⟨(close (m + 1) 1).transpose, ?_⟩
  ext s t
  have eq : s ∘ r = t ∘ r ↔ s = t := by
    constructor
    · intro e
      exact funext fun i => by simpa using (congrFun e (r.symm i))
    · rintro rfl; rfl
  simp [Matrix.mul_apply, Matrix.one_apply, entry, eq]

theorem sum_last (B D : Series 2) (m k : ℕ) (fit : k + 2 ≤ m + 1) :
    ∑ i : Fin (m + 1), relabel i (lastDensity B D m k) = total B D (m + 1) k := by
  simp only [lastDensity, total, dite_eq_left fit, relabel_window]
  exact sum_turn (anchor m k) (fun j => Op.embed (Chain.shift j fit) (density B D k))

def localTerm (P : Gate) (m k : ℕ) : Endo (m + 1) :=
  total (series P) (series (dot P)) (m + 1) k

def coeffT (P : Gate) (m k : ℕ) : Endo (m + 1) := inserted P P m k

theorem log_derivative (P : Gate) (hp : regular P) (m k : ℕ) (fit : k + 2 ≤ m + 1) :
    ((k + 1 : ℕ) : ℂ) • coeffT P m (k + 1) = ∑ p ∈ Finset.antidiagonal k,
      localTerm P m p.1 * coeffT P m p.2 := by
  unfold coeffT localTerm
  rw [← marked_sum P m k, inserted_local P (dot P) hp m k fit]
  simp only [map_sum, map_mul, relabel_all]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  rw [← Finset.sum_mul, sum_last _ _ m p.1 (by omega)]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
