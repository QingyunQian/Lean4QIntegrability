module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.CommutatorRange
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Window
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! Any k-local operator on a nonempty ring can be assembled from one arbitrary
k-site density at each start. The next-shell part of a commutator with a
nearest-neighbor Hamiltonian is the difference of the two end extensions. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Subwindow (within embed_within)
open Chain (shift offset)
open Results.XXZ.NoHigherLocalCharges.ZeroField (embed_lie commute_embed_of_disjoint)
attribute [local instance] LieRing.ofAssociativeRing

abbrev Density (d N k : ℕ) := Fin N → Op (Fin d) (Fin k)

variable {d N k : ℕ}

/-- Place one block at each start. Its entries may vary independently with the start. -/
noncomputable def assemble (bound : k ≤ N) : Density d N k →ₗ[ℂ] Op (Fin d) (Fin N) where
  toFun A := ∑ j, Op.embed (shift j bound) (A j)
  map_add' A B := by simp [Op.embed_add, Finset.sum_add_distrib]
  map_smul' c A := by simp [Op.embed_smul, Finset.smul_sum]

theorem assemble_mem_range (bound : k ≤ N) (A : Density d N k) :
    assemble bound A ∈ Chain.rangeLE (Fin d) .periodic N k := by
  change (∑ j, Op.embed (shift j bound) (A j)) ∈ _
  exact Submodule.sum_mem _ (fun j _ => Chain.embed_shift_mem_rangeLE bound le_rfl (Finset.mem_univ j) (A j))

private theorem assemble_single (bound : k ≤ N) (j : Fin N) (A : Op (Fin d) (Fin k)) :
    assemble bound (Pi.single j A) = Op.embed (shift j bound) A := by
  classical
  change (∑ i, Op.embed (shift i bound) ((Pi.single j A : Density d N k) i)) = _
  rw [Finset.sum_eq_single j, Pi.single_eq_same]
  · intro l _ ne
    rw [Pi.single_eq_of_ne ne, Op.embed_zero]
  · simp

theorem mem_range_iff_assemble (nonempty : 0 < N) (bound : k ≤ N) (Q : Op (Fin d) (Fin N)) :
    Q ∈ Chain.rangeLE (Fin d) .periodic N k ↔ ∃ A : Density d N k, assemble bound A = Q := by
  constructor
  · have includeRange : Chain.rangeLE (Fin d) .periodic N k ≤ LinearMap.range (assemble bound) := by
      apply Submodule.span_le.mpr
      rintro X (idX | ⟨m, hm, short, j, _, A, rfl⟩)
      · obtain rfl : X = 1 := idX
        let j : Fin N := ⟨0, nonempty⟩
        exact ⟨Pi.single j 1, (assemble_single bound j 1).trans (Op.embed_one _)⟩
      · let B := Op.embed (within 0 (by omega : 0 + m ≤ k)) A
        exact ⟨Pi.single j B, (assemble_single bound j B).trans (by
          simpa only [Chain.offset_zero] using embed_within j bound 0 (by omega : 0 + m ≤ k) A)⟩
    exact fun mem => includeRange mem
  · rintro ⟨A, rfl⟩
    exact assemble_mem_range _ _

/-- The subspace quotient of range k+1 by range k is detected independently at
every start by the two marked endpoints of each full density. -/
theorem assemble_lower_iff {α : Type*} (b : Module.Basis α ℂ (Matrix (Fin d) (Fin d) ℂ))
    {unit : α} (hu : b unit = 1) (room : 2 * (k + 1) ≤ N) (A : Density d N (k + 1)) :
    assemble (by omega : k + 1 ≤ N) A ∈ Chain.rangeLE (Fin d) .periodic N k ↔
      ∀ s (v : Fin (k + 1) → α), v 0 ≠ unit → v (Fin.last k) ≠ unit →
        LocalCoordinates.coeff b v (A s) = 0 := by
  rw [LocalCoordinates.range_drop_iff b hu room _ (assemble_mem_range _ _)]
  refine forall_congr' fun s => forall_congr' fun v => imp_congr_right fun left =>
    imp_congr_right fun right => ?_
  rw [← LocalCoordinates.coeff_density_sum b hu s room v left right A]
  rfl

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
