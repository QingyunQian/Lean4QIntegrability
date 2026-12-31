module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
-- Reuse the strict projection for arbitrary representatives and the ULS exchange and field identities.
import all Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.Periodic
import all Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.ULSField
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.BLBQ
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Mathlib.Tactic.Module

/-!
# The periodic Uimin–Lai–Sutherland chain with diagonal fields

Every representative has strict part `J (P - I/3)`. The scalar drops out of the
commutator. The exchange commutes with the sum of adjacent swap commutators by
the swap identity, and the uniform field commutes with every swap. The transition
`012 → 201` detects this sum even modulo all operators of range at most two.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond swapDensity swap_localIdentity)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_translationSum_lie_bonds)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (commute_siteSum_translationSum_lie)
open Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.ULSField (exchange field_commute tangent)
open BLBQ (Bond Triple ket leftP rightP)
open scoped Matrix

noncomputable section

private theorem applicable {p : Parameters} (hp : ulsDiagonal p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Applicable (periodic.family p) := by
  refine ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, ?_,
    canonDensity p, canonDensity_isBondDensity p, ?_⟩
  · intro N hN
    refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
    rw [← (canonDensity_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
    exact HokkyoNonintegrability.translationInvariant_sum _ _
  · obtain ⟨J, hJ, hK, -⟩ := hp
    change strictPart (canonDensity p) ≠ 0
    rw [strictPart_eq_bondDensity p (canonDensity_isBondDensity p), ← exchange p hK]
    intro zero
    have entry := congrArg (fun A : Bond => A ![1, 0] ![0, 1]) zero
    have ne : (![1, 0] : Fin 2 → Fin 3) ≠ ![0, 1] := by decide
    simp [tangent, swapDensity, ne, hJ] at entry

private def current : Triple := ⁅leftBond (swapDensity 3), rightBond (swapDensity 3)⁆

private theorem current_entry : current ![2, 0, 1] ![0, 1, 2] = 1 := by
  have col : current *ᵥ ket 0 1 2 = ket 2 0 1 - ket 1 2 0 := by
    simp only [current, Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, leftP, rightP]
  have h := congrFun col ![2, 0, 1]
  have ne : (![2, 0, 1] : Fin 3 → Fin 3) ≠ ![1, 2, 0] := by decide
  simpa [ket, Matrix.mulVec_single_one, ne] using h

/-- On a ring of length at least six, a block of length at most three containing
both endpoints of a three-site interval must be that interval, even across the seam. -/
private theorem block_unique {N m : ℕ} (hN : 6 ≤ N) (hm : m ≤ N) (short : m ≤ 3)
    (i j : Fin N) (a b : Fin m) (ha : Chain.shift j hm a = i)
    (hb : Chain.shift j hm b = Chain.offset i 2) : m = 3 ∧ j = i := by
  rw [← ha, Chain.shift_apply, Chain.shift_apply, offset_add] at hb
  have ab := (offset_injective j (by omega : b.val < N) (by omega : a.val + 2 < N)).mp hb
  have first : a.val = 0 := by omega
  rw [Chain.shift_apply, first, Chain.offset_zero] at ha
  exact ⟨by omega, ha⟩

/-- A single off-diagonal entry separates the translated current from the span
of *all* range-two terms, without assuming those terms are translation invariant. -/
private theorem exact_range {N : ℕ} (hN : 6 ≤ N) :
    Chain.translationSum .periodic (show 3 ≤ N by omega) current ∉
      Chain.rangeLE (Fin 3) .periodic N 2 := by
  let i : Fin N := ⟨0, by omega⟩
  have h₃ : 3 ≤ N := by omega
  let e := Chain.shift i h₃
  let s := Function.extend e ![2, 0, 1] (fun _ => (0 : Fin 3))
  let t := Function.extend e ![0, 1, 2] (fun _ => (0 : Fin 3))
  have hs : s ∘ e = ![2, 0, 1] := funext (e.injective.extend_apply ![2, 0, 1] (fun _ => 0))
  have ht : t ∘ e = ![0, 1, 2] := funext (e.injective.extend_apply ![0, 1, 2] (fun _ => 0))
  have left : s i ≠ t i := by
    have hi : e 0 = i := Chain.offset_zero i
    rw [← hi]
    exact show (s ∘ e) 0 ≠ (t ∘ e) 0 by rw [hs, ht]; decide
  have right : s (Chain.offset i 2) ≠ t (Chain.offset i 2) := by
    change (s ∘ e) 2 ≠ (t ∘ e) 2
    rw [hs, ht]
    decide
  have vanish {m : ℕ} (hm : m ≤ N) (short : m ≤ 3) (j : Fin N)
      (A : Op (Fin 3) (Fin m)) (other : ¬(m = 3 ∧ j = i)) :
      Op.embed (Chain.shift j hm) A s t = 0 := by
    rw [Op.embed_apply, ite_eq_right]
    intro off
    have hit (x : Fin N) (hx : s x ≠ t x) : ∃ a, Chain.shift j hm a = x := by
      by_contra miss
      exact hx (off x (not_exists.mp miss))
    obtain ⟨a, ha⟩ := hit i left
    obtain ⟨b, hb⟩ := hit _ right
    exact other (block_unique hN hm short i j a b ha hb)
  have value : Chain.translationSum .periodic h₃ current s t = 1 := by
    rw [Chain.translationSum, Boundary.starts, Matrix.sum_apply, Finset.sum_eq_single_of_mem i
      (Finset.mem_univ i)]
    · have off : ∀ x, (∀ a, e a ≠ x) → s x = t x := by
        intro x miss
        have hx := not_exists.mpr miss
        simp only [s, t, Function.extend_apply' _ _ x hx]
      change Op.embed e current s t = 1
      rw [Op.embed_apply, ite_eq_left off, hs, ht, current_entry]
    · exact fun j _ hj => vanish h₃ le_rfl j current fun h => hj h.2
  have lower {Q : Op (Fin 3) (Fin N)} (hq : Q ∈ Chain.rangeLE (Fin 3) .periodic N 2) :
      Q s t = 0 := by
    induction hq using Submodule.span_induction with
    | mem Q h =>
      rcases h with rfl | ⟨m, hm, hk, j, _, A, rfl⟩
      · exact Matrix.one_apply_ne fun eq => left (congrFun eq i)
      · exact vanish hm (by omega) j A fun h => by omega
    | zero => rfl
    | add A B _ _ hA hB => simp [Matrix.add_apply, hA, hB]
    | smul c A _ hA => simp [Matrix.smul_apply, hA]
  exact fun h => one_ne_zero (value.symm.trans (lower h))

private theorem charge_eq {p : Parameters} {J : ℝ} (hK : p.K = (J / 2) • blbqExchange 1 1)
    {N : ℕ} (h₃ : 3 ≤ N) :
    charge h₃ (bondDensity p) 0 =
      (Complex.I * (J : ℂ) ^ 2) • Chain.translationSum .periodic h₃ current := by
  have local_eq : ⁅leftBond (bondDensity p), rightBond (bondDensity p)⁆ =
      (J : ℂ) ^ 2 • current := by
    rw [← exchange p hK]
    simp only [tangent, current, leftBond, rightBond, Op.embed_smul, Op.embed_add,
      Op.embed_one, Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [charge, local_eq]
  simp only [Chain.translationSum, Op.embed_zero, Finset.sum_const_zero, add_zero,
    Op.embed_smul, ← Finset.smul_sum, smul_smul]

private theorem conserved {p : Parameters} {J : ℝ} (hK : p.K = (J / 2) • blbqExchange 1 1)
    {N : ℕ} (hN : 6 ≤ N) :
    Commute (hamiltonian .periodic p N)
      (Chain.translationSum .periodic (show 3 ≤ N by omega) current) := by
  have h₂ : 2 ≤ N := by omega
  rw [hamiltonian, dite_eq_left h₂, ← exchange p hK, tangent]
  apply Commute.add_left
  · have swap := commute_translationSum_lie_bonds (show 4 ≤ N by omega) (swap_localIdentity 3)
    simp only [Chain.translationSum, Op.embed_smul, Op.embed_add, Op.embed_one,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    exact (swap.add_left ((Commute.sum_left _ _ _ fun _ _ => Commute.one_left _).smul_left _)).smul_left _
  · exact commute_siteSum_translationSum_lie _ _ (field_commute (potential p))

public theorem periodicULSDiagonal :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.ulsDiagonal where
  nonempty := RegularTwoParameterRMatrix.periodicULSDiagonal.nonempty
  applicable _ hp := applicable hp
  satisfies (p : Parameters) hp := by
    obtain ⟨J, hJ, hK, -⟩ := hp
    intro h hdens
    refine ⟨(0 : Bond), Matrix.isHermitian_zero, 6, le_rfl, fun N _ hN => ?_⟩
    have h₃ : 3 ≤ N := by omega
    let Q := charge h₃ (strictPart (d := 3) h) 0
    change Q ∈ Chain.rangeLE (Fin 3) .periodic N 3 ∧
      Q ∉ Chain.rangeLE (Fin 3) .periodic N 2 ∧ Commute (hamiltonian .periodic p N) Q
    unfold Q
    rw [strictPart_eq_bondDensity p hdens, charge_eq hK]
    have nz := mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hJ))
    exact ⟨Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE h₃ le_rfl current),
      fun h₂ => exact_range hN ((Submodule.smul_mem_iff _ nz).mp h₂),
      (conserved hK hN).smul_right _⟩

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
