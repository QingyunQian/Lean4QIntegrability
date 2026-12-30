module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainLeading

/-!
# Exact support from an injective interaction

The translated density has the same highest part as the iterated
commutator string. Terms carried by the tail are one site shorter.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Chain (translationSum rangeLE)
open FiniteReduction

variable {B D : Series 2} (reg : coeff 0 B = 1) (dot : coeff 0 D = coeff 1 B)

include reg dot in
theorem shape (k : ℕ) :
    ∃ A : Endo (k + 1), density B D k = tail (k + 1) A + string (coeff 1 B) k := by
  induction k with
  | zero =>
    exact ⟨0, by rw [density, transport_zero reg D, dot, map_zero, string_zero, zero_add (coeff 1 B)]⟩
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨coeff (k + 1) (transport B D k), ?_⟩
    rw [density_step reg D, hA, ← string_left (coeff 1 B) k]
    congr 1
    change ⁅front (k + 1) (coeff 1 B), tail (k + 2) (tail (k + 1) A + _)⁆ =
      ⁅front (k + 1) (coeff 1 B), tail (k + 2) _⁆
    rw [map_add, lie_add, (commute_tail _ A).lie_eq, zero_add]

variable {N : ℕ}

/-- Off the active range the value is immaterial. -/
def total (B D : Series 2) (N k : ℕ) : Endo N :=
  if h : k + 2 ≤ N then translationSum .periodic h (density B D k) else 0

theorem total_local (k : ℕ) (fit : k + 2 ≤ N) :
    total B D N k ∈ rangeLE Site .periodic N (k + 2) := by
  rw [total, dite_eq_left fit]
  exact Chain.translationSum_mem_rangeLE fit le_rfl _

include reg dot in
theorem total_zero (size : 2 ≤ N) :
    total B D N 0 = translationSum .periodic size (coeff 1 B) := by
  rw [total, dite_eq_left size, density, transport_zero reg D, dot]

include reg dot in
theorem lower_terms (k : ℕ) (fit : k + 2 ≤ N) :
    total B D N k - charge (coeff 1 B) k fit ∈ rangeLE Site .periodic N (k + 1) := by
  obtain ⟨A, hA⟩ := shape reg dot k
  rw [total, dite_eq_left fit, hA]
  change (∑ i : Fin N, Op.embed (Chain.shift i fit) (tail (k + 1) A + _)) -
    (∑ i : Fin N, Op.embed (Chain.shift i fit) (string (coeff 1 B) k)) ∈ _
  simp only [Op.embed_add, Finset.sum_add_distrib, add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  change Op.embed (Chain.shift i fit) (Op.embed (Subwindow.within 1 _) A) ∈ _
  rw [Subwindow.embed_within]
  exact Chain.embed_shift_mem_rangeLE (by omega) le_rfl (Finset.mem_univ _) _

theorem top_ne {h u : Bond} (strict : HokkyoNonintegrability.IsStrictPart h u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u)
    (k : ℕ) (room : 2 * (k + 2) ≤ N) :
    top (N := N) h (by decide : 0 < 3) k ≠ 0 := by
  let hd : 0 < 3 := by decide
  induction k with
  | zero =>
    intro vanishes
    have low := (assemble_lower hd (n := 0) room (fun _ => string h 0)).mpr vanishes
    change charge h 0 _ ∈ _ at low
    rw [← hamiltonian_charge] at low
    exact periodic_bond_sum_not_range_one hd
      (density_not_range_one (by decide : 2 ≤ 3) strict inj) (by omega) low
  | succ k ih =>
    intro vanishes
    apply ih (by omega)
    apply physical_left_injective N hd strict inj k
    rw [map_zero, top_iterated h hd strict inj k]
    rw [top_iterated h hd strict inj (k + 1)] at vanishes
    exact vanishes

include reg dot in
theorem total_strict {u : Bond} (strict : HokkyoNonintegrability.IsStrictPart (coeff 1 B) u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u)
    (k : ℕ) (room : 2 * (k + 2) ≤ N) :
    total B D N k ∉ rangeLE Site .periodic N (k + 1) := by
  intro low
  have fit : k + 2 ≤ N := by omega
  have z := Submodule.sub_mem _ low (lower_terms reg dot k fit)
  rw [sub_sub_cancel] at z
  apply top_ne strict inj k room
  exact (assemble_lower (by decide : 0 < 3) room (fun _ => string (coeff 1 B) k)).mp z

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
