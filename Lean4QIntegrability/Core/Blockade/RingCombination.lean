module

public import Lean4QIntegrability.Core.Blockade.RingSum
public import Lean4QIntegrability.Core.Physical.Locality
public import Lean4QIntegrability.Core.Quasilocal.Charges

/-! # Finite real combinations of translation sums

Pad each fixed density to a common width before taking its linear combination.
The obstruction to a scalar combination only uses the locality filtration. -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Filter

variable {m : ℕ}

namespace BlockadeFamily

/-- One fixed full-space density realizes the family at every sufficiently
large allowed length. Both its width and its entries are independent of length. -/
def EventuallyRingSum (H : BlockadeFamily .periodic) (Q : H.toPhysical.OperatorFamily) : Prop :=
  ∃ (k : ℕ) (D : Op (Fin 2) (Fin k)),
    ∀ᶠ L : H.toPhysical.sizes in H.toPhysical.lengthFilter, ∃ h : k ≤ L.val,
      Q L.val L.property = Blockade.ringSum (L := L.val) h D

open Blockade

private theorem ringSum_sum {k L : ℕ} (h : k ≤ L) (s : Finset (Fin m))
    (D : Fin m → Op (Fin 2) (Fin k)) :
    ringSum h (∑ a ∈ s, D a) = ∑ a ∈ s, ringSum h (D a) := by
  induction s using Finset.induction_on with
  | empty => simpa using ringSum_smul h 0 (0 : Op (Fin 2) (Fin k))
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ringSum_add, ih]

/-- A common width suffices for every coefficient vector, even when the
original widths and the thresholds from which they work vary by summand. -/
theorem EventuallyRingSum.realCombination {H : BlockadeFamily .periodic}
    {X : Fin m → H.toPhysical.OperatorFamily} (each : ∀ a, H.EventuallyRingSum (X a))
    (v : Fin m → ℝ) : H.EventuallyRingSum (H.toPhysical.realCombination X v) := by
  unfold EventuallyRingSum at each
  choose k D represented using each
  let w := Finset.univ.sup k
  have fit (a : Fin m) : k a ≤ w := Finset.le_sup (f := k) (Finset.mem_univ a)
  let padded (a : Fin m) := Op.embed (Fin.castLEEmb (fit a)) (D a)
  refine ⟨w, ∑ a, (v a : ℂ) • padded a, ?_⟩
  have room : ∀ᶠ L in H.toPhysical.lengthFilter, w ≤ L.val :=
    (H.toPhysical.eventually_length_iff _).mpr ⟨w, fun _ _ h => h⟩
  filter_upwards [room, eventually_all.mpr represented] with L hL equations
  refine ⟨hL, ?_⟩
  unfold PhysicalChainFamily.realCombination
  rw [ringSum_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨_, eq⟩ := equations a
  rw [eq, ringSum_smul]
  exact congrArg ((v a : ℂ) • ·) (ringSum_pad (fit a) hL (D a)).symm

end BlockadeFamily

namespace PhysicalChainFamily

variable {H : PhysicalChainFamily .periodic} {X : Fin m → H.OperatorFamily}
  {R : Fin m → ℕ} {v : Fin m → ℝ}

/-- The last nonzero coefficient of a sum of strictly increasing exact
ranges cannot be cancelled by shorter operators or by a scalar. -/
theorem realCombination_ne_scalar {L : ℕ} {hL : L ∈ H.sizes} (strict : StrictMono R)
    (ranges : ∀ a, (H.locality L hL).ExactRange (X a L hL) (R a))
    (hv : v ≠ 0) (z : ℂ) : H.realCombination X v L hL ≠ z • (1 : H.Phys L hL) := by
  let S := Finset.univ.filter fun a => v a ≠ 0
  have nonempty : S.Nonempty := by
    by_contra empty
    apply hv
    funext a
    by_contra nz
    exact empty ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, nz⟩⟩
  let a := S.max' nonempty
  have nz : v a ≠ 0 := (Finset.mem_filter.mp (S.max'_mem nonempty)).2
  have nz' : (v a : ℂ) ≠ 0 := by exact_mod_cast nz
  let V := (H.locality L hL).space (R a - 1)
  have lower : ∑ j ∈ Finset.univ.erase a, (v j : ℂ) • X j L hL ∈ V := by
    apply V.sum_mem
    intro j hj
    by_cases zero : v j = 0
    · simp [zero]
    have mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, zero⟩
    have before : j < a := lt_of_le_of_ne (S.le_max' _ mem) (Finset.mem_erase.mp hj).1
    exact V.smul_mem _ ((ranges j).mem_iff.mpr (Nat.le_sub_one_of_lt (strict before)))
  intro eq
  have scalar : z • (1 : H.Phys L hL) ∈ V := V.smul_mem _ (H.one_mem_localSpace L hL _)
  rw [← eq, realCombination, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at scalar
  have scaled : (v a : ℂ) • X a L hL ∈ V := by
    simpa only [add_sub_cancel_left] using V.sub_mem scalar lower
  apply (ranges a).2.2
  simpa only [inv_smul_smul₀ nz'] using V.smul_mem (v a : ℂ)⁻¹ scaled

/-- The exact ranges need only hold eventually, separately for each family. -/
theorem eventually_realCombination_ne_scalar (strict : StrictMono R)
    (ranges : ∀ a, ∀ᶠ L in H.lengthFilter,
      (H.locality L.val L.property).ExactRange (X a L.val L.property) (R a))
    (hv : v ≠ 0) :
    ∀ᶠ L in H.lengthFilter, ∀ z : ℂ,
      H.realCombination X v L.val L.property ≠ z • (1 : H.Phys L.val L.property) := by
  filter_upwards [eventually_all.mpr ranges] with L h
  exact realCombination_ne_scalar strict h hv

end PhysicalChainFamily

end
end Lean4QIntegrability
