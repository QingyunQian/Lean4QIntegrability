module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.PhysicalStrings
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TwoLocalQuotient

/-! On a fixed sufficiently large ring the two-site test generates all leading
solutions. A shorter correction cancels the top of an inhomogeneous commutator
exactly when its prescribed top belongs to the range of the boundary difference. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Highest PhysicalStrings
attribute [local instance] LieRing.ofAssociativeRing
namespace FiniteReduction

variable {N d n : ℕ} {h u : Op (Fin d) (Fin 2)} (hd : 0 < d)
  (strict : HokkyoNonintegrability.IsStrictPart h u) (inj : HokkyoNonintegrability.InjectiveInteraction u)

abbrev localSpace (d N k : ℕ) := Chain.rangeLE (Fin d) .periodic N k

/-- Adding an arbitrary prescribed density at the next order to a physical
commutator drops one range precisely when its highest coefficients are the
boundary difference of the shorter density. -/
theorem cancel_iff (room : 2 * (n + 3) ≤ N) (A : Density d N (n + 2)) (W : Density d N (n + 3)) :
    assemble (by omega : n + 3 ≤ N) W +
      ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, assemble (by omega : n + 2 ≤ N) A⁆ ∈
        Chain.rangeLE (Fin d) .periodic N (n + 2) ↔
    (physicalExtensions N hd strict inj).difference n (read hd A) = read hd W := by
  let T := physicalExtensions N hd strict inj
  let L : Density d N (n + 3) := fun j => growLeft h (A (next N j))
  let R : Density d N (n + 3) := fun j => growRight h (A j)
  let J : Density d N (n + 2) := fun j => internalBracket h (A j)
  let big : n + 3 ≤ N := by omega
  let small : n + 2 ≤ N := by omega
  have intMem := assemble_mem_range small J
  rw [hamiltonian_lie_assemble big]
  change assemble big W + (assemble big (L - R) + assemble small J) ∈ _ ↔ _
  rw [← add_assoc, Submodule.add_mem_iff_left _ intMem, ← map_add, assemble_lower hd room,
    map_add, map_sub, read_left hd h A, read_right hd h A]
  change read hd W + (T.left n (read hd A) - T.right n (read hd A)) = 0 ↔
    T.right n (read hd A) - T.left n (read hd A) = read hd W
  rw [← add_sub_assoc, sub_eq_zero, sub_eq_iff_eq_add, eq_comm]

theorem leading_iff (room : 2 * (n + 3) ≤ N) (A : Density d N (n + 2)) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, assemble (by omega : n + 2 ≤ N) A⁆ ∈
        Chain.rangeLE (Fin d) .periodic N (n + 2) ↔
      (physicalExtensions N hd strict inj).right n (read hd A) =
        (physicalExtensions N hd strict inj).left n (read hd A) := by
  simpa only [map_zero, zero_add, Extensions.difference, LinearMap.sub_apply, sub_eq_zero] using
    cancel_iff hd strict inj room A 0

theorem hamiltonian_charge (fits : 2 ≤ N) :
    Chain.translationSum .periodic fits h = charge h 0 fits := by
  simp only [charge, string_zero, assemble, LinearMap.coe_mk, AddHom.coe_mk, Chain.translationSum, Boundary.starts]

/-- The project criterion quantifies over bounded-commutator two-site
operators. In the exact-range coordinates its solutions are precisely the
multiples of the highest part of the physical Hamiltonian. -/
theorem base_unique (room : 6 ≤ N)
    (test : ∀ Q : Op (Fin d) (Fin N), Q ∈ localSpace d N 2 →
      ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, Q⁆ ∈ localSpace d N 2 →
      ∃ c : ℂ, Q - c • Chain.translationSum .periodic (by omega : 2 ≤ N) h ∈ localSpace d N 1)
    (X : Highest d N 0)
    (eq : (physicalExtensions N hd strict inj).right 0 X = (physicalExtensions N hd strict inj).left 0 X) :
    ∃ c : ℂ, X = c • top h hd 0 := by
  let A := realize hd X
  have he : read hd A = X := read_realize hd X
  have low := (leading_iff hd strict inj (n := 0) room A).mpr (by rwa [he])
  obtain ⟨c, hc⟩ := test _ (assemble_mem_range _ A) low
  rw [hamiltonian_charge, charge, ← map_smul, ← map_sub] at hc
  replace hc := (assemble_lower hd (n := 0) (by omega) _).mp hc
  rw [map_sub, map_smul, sub_eq_zero, he] at hc
  exact ⟨c,hc⟩

include strict inj in
private theorem top_one_nonzero (dim : 2 ≤ d) (room : 6 ≤ N) : top (N := N) h hd 1 ≠ 0 := by
  have base : top (N := N) h hd 0 ≠ 0 := by
    intro vanishes
    have low := (assemble_lower hd (n := 0) (by omega : 2 * (0 + 2) ≤ N) (fun _ => string h 0)).mpr vanishes
    change charge h 0 _ ∈ _ at low
    rw [← hamiltonian_charge] at low
    exact periodic_bond_sum_not_range_one hd (density_not_range_one dim strict inj) (by omega) low
  intro zero
  rw [top_iterated h hd strict inj 1] at zero
  apply base
  apply physical_left_injective N hd strict inj 0
  rw [map_zero]
  exact zero

/-- A zero base obstruction would construct a physical three-site solution
whose top is the nonzero nearest-neighbor bond commutator. -/
theorem base_nonzero (dim : 2 ≤ d) (room : 6 ≤ N)
    (test : ∀ Q : Op (Fin d) (Fin N), Q ∈ localSpace d N 3 →
      ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, Q⁆ ∈ localSpace d N 2 → Q ∈ localSpace d N 2) :
    (insertions (N := N) h hd strict inj).base ≠ 0 := by
  let T := physicalExtensions N hd strict inj
  let F := insertions (N := N) h hd strict inj
  let W : Density d N 3 := fun _ => internalBracket h (string h 1)
  have cls : (T.corrections 0).mkQ (read hd W) = F.base := by
    simpa only [T, F, W, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Fin.sum_univ_two, Extensions.Insertions.base] using internal_class (N := N) h hd strict inj 0
  intro zero
  have rhs : read hd W ∈ T.corrections 0 := (Submodule.Quotient.mk_eq_zero _).mp (cls.trans zero)
  obtain ⟨X,hX⟩ := rhs
  let A := realize hd X
  have eq : T.difference 0 (read hd A) = read hd W := by rw [show read hd A = X from read_realize hd X]; exact hX
  let H := Chain.translationSum .periodic (by omega : 2 ≤ N) h
  let C := charge h 1 (by omega : 3 ≤ N)
  let B := assemble (by omega : 2 ≤ N) A
  have bLow : B ∈ localSpace d N 2 := assemble_mem_range _ A
  have chargeThree : C + B ∈ localSpace d N 3 :=
    Submodule.add_mem _ (assemble_mem_range _ _) (Chain.rangeLE_mono (by decide : 2 ≤ 3) bLow)
  have lieLow : ⁅H,C + B⁆ ∈ localSpace d N 2 := by
    rw [lie_add, show ⁅H,C⁆ = assemble (by omega : 3 ≤ N) W from charge_lie h 1 (by omega)]
    exact (cancel_iff hd strict inj (n := 0) room A W).mpr eq
  have drop : C ∈ localSpace d N 2 := (Submodule.add_mem_iff_left _ bLow).mp (test _ chargeThree lieLow)
  exact top_one_nonzero hd strict inj dim room ((assemble_lower hd (n := 1) room _).mp drop)

/-- An internal commutator has nonzero class at every order, because twice
its class is a positive integer multiple of an injective prolongation of the
three-site class. -/
theorem internal_nonzero (base : (insertions (N := N) h hd strict inj).base ≠ 0) (n : ℕ) :
    ((physicalExtensions N hd strict inj).corrections n).mkQ
      (read hd (fun _ => internalBracket h (string h (n + 1)))) ≠ 0 := by
  let T := physicalExtensions N hd strict inj
  let F := insertions (N := N) h hd strict inj
  intro zero
  rw [internal_class h hd strict inj n] at zero
  have scaled := F.sum_obstruction n
  change (∑ s : Fin (n + 2), F.atOrder n s.val) = 0 at zero
  rw [zero, add_zero] at scaled
  have vanished : T.iteratedProlong n F.base = 0 := by
    have e : ((n + 2 : ℕ) : ℂ) • T.iteratedProlong n F.base = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact scaled.symm
    exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast (show n + 2 ≠ 0 by omega))
  apply base
  apply T.iteratedProlong_injective n
  rwa [map_zero]

/-- On each fixed sufficiently large ring a conserved density strictly above
range two loses its two marked endpoints. -/
theorem conserved_drop (n : ℕ) (room : 2 * (n + 4) ≤ N)
    (unique : ∀ X : Highest d N 0, (physicalExtensions N hd strict inj).right 0 X =
      (physicalExtensions N hd strict inj).left 0 X → ∃ c : ℂ, X = c • top h hd 0)
    (base : (insertions (N := N) h hd strict inj).base ≠ 0)
    (Q : Op (Fin d) (Fin N)) (localQ : Q ∈ localSpace d N (n + 3))
    (conserved : ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h,Q⁆ = 0) :
    Q ∈ localSpace d N (n + 2) := by
  let T := physicalExtensions N hd strict inj
  let H := Chain.translationSum .periodic (by omega : 2 ≤ N) h
  let fits : n + 3 ≤ N := by omega
  let W : Density d N (n + 3) := fun _ => internalBracket h (string h (n + 1))
  let C := charge h (n + 1) fits
  obtain ⟨A,rfl⟩ := (mem_range_iff_assemble (by omega) fits Q).mp localQ
  have bounded : ⁅H,assemble fits A⁆ ∈ localSpace d N (n + 3) := conserved ▸ Submodule.zero_mem _
  have eq := (leading_iff hd strict inj (n := n + 1) room A).mp bounded
  obtain ⟨c,hc⟩ := T.leading_multiple (top h hd 0) unique (n + 1) (read hd A) eq
  rw [← top_iterated h hd strict inj] at hc
  let B : Density d N (n + 3) := A - c • (fun _ => string h (n + 1))
  have topB : read hd B = 0 := by
    change read hd (A - _) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hc
  have small := (assemble_lower hd (n := n + 1) (by omega) B).mpr topB
  obtain ⟨D,hD⟩ := (mem_range_iff_assemble (by omega) (by omega : n + 2 ≤ N) _).mp small
  have split : assemble fits A = c • C + assemble (by omega : n + 2 ≤ N) D := by
    rw [hD]
    change assemble fits A = c • assemble fits _ + assemble fits (A - _)
    rw [map_sub, map_smul, add_sub_cancel]
  have zero : assemble fits (c • W) + ⁅H,assemble (by omega : n + 2 ≤ N) D⁆ = 0 := by
    rw [map_smul, ← show ⁅H,C⁆ = assemble fits W from charge_lie h (n + 1) (by omega),
      ← lie_smul, ← lie_add, ← split]
    exact conserved
  have correction := (cancel_iff hd strict inj (n := n) (by omega) D (c • W)).mp (zero ▸ Submodule.zero_mem _)
  have quotient : (T.corrections n).mkQ (read hd (c • W)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨read hd D, correction⟩
  rw [map_smul, map_smul] at quotient
  have cZero := (smul_eq_zero.mp quotient).resolve_right (internal_nonzero hd strict inj base n)
  rw [split, cZero, zero_smul, zero_add]
  exact assemble_mem_range _ D

end FiniteReduction
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
