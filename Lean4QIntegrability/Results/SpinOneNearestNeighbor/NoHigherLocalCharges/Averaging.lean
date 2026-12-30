module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Unique
import Mathlib.Tactic.Module

/-!
# A local obstruction to all higher leading terms

The order-three test only asks whether a correction can remove the
two marked endpoints. If a site-dependent correction does so, its
average also works. This is weaker than a full divergence equation.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Chain (offset translationSum rangeLE)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings FiniteReduction
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

def cubic (h : Bond) : Triple :=
  ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆

def Obstructed (h : Bond) : Prop := ∀ D, ¬ Short (cubic h + growth h D D)

theorem Short.smul {U : Triple} (hu : Short U) (c : ℂ) : Short (c • U) := by
  obtain ⟨A,B,rfl⟩ := hu
  refine ⟨c • A, c • B, ?_⟩
  rw [smul_add, leftBond, rightBond, leftBond, rightBond, Op.embed_smul, Op.embed_smul]

theorem short_sum {N : ℕ} (U : Fin N → Triple) (hu : ∀ i, Short (U i)) :
    Short (∑ i, U i) := by
  choose X Y h using hu
  refine ⟨∑ i, X i, ∑ i, Y i, ?_⟩
  simp only [h, leftBond, rightBond, Finset.sum_add_distrib, Op.embed_sum]

theorem average {N : ℕ} (pos : 0 < N) (h : Bond) (A : Density 3 N 2)
    (van : ∀ i, Short (cubic h + growth h (A i) (A (offset i 1)))) :
    ∃ D, Short (cubic h + growth h D D) := by
  have low := short_sum _ van
  have nextSum : ∑ i, A (offset i 1) = ∑ i, A i := (Highest.next N).sum_comp A
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt pos)
  have sum : ∑ i, (cubic h + growth h (A i) (A (offset i 1))) =
      (N : ℂ) • cubic h + growth h (∑ i, A i) (∑ i, A i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
    congr 1
    have gl : (∑ i, ⁅leftBond h, rightBond (A (offset i 1))⁆) =
        ⁅leftBond h, rightBond (∑ i, A i)⁆ := by
      conv_rhs => rw [← nextSum, rightBond, Op.embed_sum, lie_sum]
      rfl
    rw [show (fun i => growth h (A i) (A (offset i 1))) = fun i =>
        ⁅leftBond h, rightBond (A (offset i 1))⁆ - ⁅leftBond (A i), rightBond h⁆ from rfl,
      Finset.sum_sub_distrib, gl, growth]
    simp only [leftBond, Op.embed_sum, sum_lie]
  rw [sum] at low
  refine ⟨(N : ℂ)⁻¹ • ∑ i, A i, ?_⟩
  have sc := low.smul (N : ℂ)⁻¹
  rw [smul_add, inv_smul_smul₀ nz] at sc
  simpa only [growth, leftBond, rightBond, Op.embed_smul, lie_smul, smul_lie, smul_sub] using sc

theorem internal (h : Bond) : internalBracket (n := 2) h (string h 1) = cubic h := by
  have e : string h 1 = ⁅leftBond h, rightBond h⁆ := by
    rw [string, NestedBonds.chain, NestedBonds.chain, bond, bond, dite_eq_left (by decide),
      dite_eq_left (by decide), within_left, within_right]
  rw [internalBracket, Fin.sum_univ_two, e]
  change ⁅Op.embed (Subwindow.within 0 (by decide : 0 + 2 ≤ 3)) h,_⁆ +
    ⁅Op.embed (Subwindow.within 1 (by decide : 1 + 2 ≤ 3)) h,_⁆ = _
  rw [within_left, within_right, cubic, add_lie]

theorem nonzero_base {h : Bond} {G : Frame} {N : ℕ} (sym : mirror h = h)
    (span : Spanning h G) (obs : Obstructed h) (room : 6 ≤ N) :
    (insertions (N := N) h (by decide : 0 < 3) (strict h) (injective sym span)).base ≠ 0 := by
  let hd : 0 < 3 := by decide
  let inj := injective sym span
  let T := physicalExtensions N hd (strict h) inj
  let F := insertions (N := N) h hd (strict h) inj
  let W : Density 3 N 3 := fun _ => internalBracket h (string h 1)
  have cls : (T.corrections 0).mkQ (read hd W) = F.base := by
    simpa only [T, F, W, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Fin.sum_univ_two,
      Extensions.Insertions.base] using internal_class (N := N) h hd (strict h) inj 0
  intro zero
  have rhs : read hd W ∈ T.corrections 0 :=
    (Submodule.Quotient.mk_eq_zero _).mp (cls.trans zero)
  obtain ⟨X,hX⟩ := rhs
  let A := realize hd X
  have eq : T.difference 0 (read hd A) = read hd W := by
    rw [show read hd A = X from read_realize hd X]
    exact hX
  have low := (cancel_iff hd (strict h) inj (n := 0) room A W).mpr eq
  have e : W = fun _ => cubic h := funext fun _ => internal h
  rw [e] at low
  obtain ⟨D, d⟩ := average (by omega) h A (growth_of_mem room h A (cubic h) low)
  exact obs D d

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
