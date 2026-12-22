module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.MarkedGrowth

/-! A sum of site-dependent densities that vanishes on one sufficiently long
ring forces the translation sum of the total density to vanish on every ring.
A density without coefficients at words marked at both ends is moved into a
window one site shorter, which leaves its sum over the ring unchanged. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition

open HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Highest (next)
open LocalCoordinates
open Subwindow (within embed_within)
open Chain (shift offset)
open Module

variable {α : Type*} [Fintype α] [DecidableEq α] {d k N : ℕ}
variable (b : Basis α ℂ (Matrix (Fin d) (Fin d) ℂ)) (unit : α)

/-- The words that start with the identity, read on the last sites. -/
noncomputable def dropFirst : Op (Fin d) (Fin (k + 1)) →ₗ[ℂ] Op (Fin d) (Fin k) :=
  ∑ v : Fin (k + 1) → α,
    if v 0 = unit then (coeff b v).smulRight (word b (Fin.tail v)) else 0

/-- The words that start with a marked letter and end with the identity, read on the
first sites. -/
noncomputable def dropLast : Op (Fin d) (Fin (k + 1)) →ₗ[ℂ] Op (Fin d) (Fin k) :=
  ∑ v : Fin (k + 1) → α,
    if v 0 ≠ unit ∧ v (Fin.last k) = unit then (coeff b v).smulRight (word b (Fin.init v))
    else 0

variable {b unit}

omit [Fintype α] [DecidableEq α] in
private theorem embed_tail (hu : b unit = 1) (v : Fin (k + 1) → α) (first : v 0 = unit) :
    Op.embed (within 1 (by omega : 1 + k ≤ k + 1)) (word b (Fin.tail v)) = word b v := by
  apply embed_word b _ hu
  · intro i
    rw [show (within 1 (by omega : 1 + k ≤ k + 1)) i = i.succ by
      apply Fin.ext; simp [within, Nat.add_comm]]
    rfl
  · intro i absent
    cases i using Fin.cases with
    | zero => exact first
    | succ j => exact (absent ⟨j, by apply Fin.ext; simp [within, Nat.add_comm]⟩).elim

omit [Fintype α] [DecidableEq α] in
private theorem embed_init (hu : b unit = 1) (v : Fin (k + 1) → α)
    (last : v (Fin.last k) = unit) :
    Op.embed (within 0 (by omega : 0 + k ≤ k + 1)) (word b (Fin.init v)) = word b v := by
  apply embed_word b _ hu
  · intro i
    rw [show (within 0 (by omega : 0 + k ≤ k + 1)) i = i.castSucc by
      apply Fin.ext; simp [within]]
    rfl
  · intro i absent
    cases i using Fin.lastCases with
    | last => exact last
    | cast j => exact (absent ⟨j, by apply Fin.ext; simp [within]⟩).elim

/-- An operator without coefficients at the words marked at both ends is the sum of
its two shorter parts, one placed on the last sites and one on the first. -/
theorem split (hu : b unit = 1) (X : Op (Fin d) (Fin (k + 1)))
    (top : ∀ v : Fin (k + 1) → α, v 0 ≠ unit → v (Fin.last k) ≠ unit → coeff b v X = 0) :
    X = Op.embed (within 1 (by omega : 1 + k ≤ k + 1)) (dropFirst b unit X) +
      Op.embed (within 0 (by omega : 0 + k ≤ k + 1)) (dropLast b unit X) := by
  conv_lhs => rw [← reconstruct b X]
  simp only [dropFirst, dropLast, LinearMap.sum_apply, Op.embed_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases first : v 0 = unit
  · simp [first, Op.embed_smul, embed_tail hu v first]
  · by_cases last : v (Fin.last k) = unit
    · simp [first, last, Op.embed_smul, embed_init hu v last]
    · simp [first, last, top v first last]

omit [Fintype α] [DecidableEq α] in
theorem translationSum_add (fits : k ≤ N) (X Y : Op (Fin d) (Fin k)) :
    Chain.translationSum .periodic fits (X + Y) =
      Chain.translationSum .periodic fits X + Chain.translationSum .periodic fits Y := by
  simp only [Chain.translationSum, Op.embed_add, Finset.sum_add_distrib]

omit [Fintype α] [DecidableEq α] in
theorem translationSum_smul (fits : k ≤ N) (c : ℂ) (X : Op (Fin d) (Fin k)) :
    Chain.translationSum .periodic fits (c • X) = c • Chain.translationSum .periodic fits X := by
  simp only [Chain.translationSum, Op.embed_smul, Finset.smul_sum]

omit [Fintype α] [DecidableEq α] in
/-- Moving a density to the last sites of a longer window does not change its sum. -/
theorem translationSum_within_one (fits : k + 1 ≤ N) (Y : Op (Fin d) (Fin k)) :
    Chain.translationSum .periodic fits (Op.embed (within 1 (by omega : 1 + k ≤ k + 1)) Y) =
      Chain.translationSum .periodic (by omega : k ≤ N) Y := by
  simp only [Chain.translationSum, Boundary.starts, embed_within]
  exact (next N).sum_comp fun j => Op.embed (shift j (by omega : k ≤ N)) Y

omit [Fintype α] [DecidableEq α] in
/-- Moving a density to the first sites of a longer window does not change its sum. -/
theorem translationSum_within_zero (fits : k + 1 ≤ N) (Y : Op (Fin d) (Fin k)) :
    Chain.translationSum .periodic fits (Op.embed (within 0 (by omega : 0 + k ≤ k + 1)) Y) =
      Chain.translationSum .periodic (by omega : k ≤ N) Y := by
  simp only [Chain.translationSum, Boundary.starts, embed_within, Chain.offset_zero]

omit [Fintype α] [DecidableEq α] in
/-- A site-dependent density placed on the first sites of a longer window. -/
theorem assemble_within_zero (fits : k + 1 ≤ N) (Z : Density d N k) :
    assemble fits (fun s => Op.embed (within 0 (by omega : 0 + k ≤ k + 1)) (Z s)) =
      assemble (by omega : k ≤ N) Z := by
  simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, embed_within, Chain.offset_zero]

omit [Fintype α] [DecidableEq α] in
/-- A site-dependent density placed on the last sites of a longer window starts one
site later. -/
theorem assemble_within_one (fits : k + 1 ≤ N) (Y : Density d N k) :
    assemble fits (fun s => Op.embed (within 1 (by omega : 1 + k ≤ k + 1)) (Y s)) =
      assemble (by omega : k ≤ N) (fun s => Y ((next N).symm s)) := by
  simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, embed_within]
  refine Eq.trans ?_ ((next N).sum_comp fun s =>
    Op.embed (shift s (by omega : k ≤ N)) (Y ((next N).symm s)))
  exact Finset.sum_congr rfl fun s _ => by rw [Equiv.symm_apply_apply]; rfl

omit [Fintype α] [DecidableEq α] in
/-- If the sum of site-dependent densities vanishes on one ring with room for two
windows, the translation sum of the total density vanishes on every ring. -/
theorem translationSum_total_eq_zero (hd : 0 < d) (hu : b unit = 1) (k : ℕ) :
    ∀ {N₀ : ℕ} (room : 2 * k ≤ N₀) (_ : 0 < N₀) (E : Density d N₀ k),
      assemble (by omega : k ≤ N₀) E = 0 →
        ∀ {N : ℕ} (fits : k ≤ N), Chain.translationSum .periodic fits (∑ s, E s) = 0 := by
  classical
  have : Finite α := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite α
  induction k with
  | zero =>
    intro N₀ _ positive E zero N fits
    have scalar (X : Op (Fin d) (Fin 0)) : X = X default default • (1 : Op (Fin d) (Fin 0)) := by
      ext s t
      rw [Subsingleton.elim s default, Subsingleton.elim t default]
      simp
    have placed (e : Fin 0 ↪ Fin N₀) (X : Op (Fin d) (Fin 0)) :
        Op.embed e X = X default default • (1 : Op (Fin d) (Fin N₀)) := by
      conv_lhs => rw [scalar X, Op.embed_smul, Op.embed_one]
    have total : (∑ s, E s default default) • (1 : Op (Fin d) (Fin N₀)) = 0 := by
      rw [Finset.sum_smul, ← zero]
      exact (Finset.sum_congr rfl fun s _ => (placed _ (E s)).symm)
    have entry := congrFun (congrFun total fun _ => (⟨0, hd⟩ : Fin d)) fun _ => ⟨0, hd⟩
    have vanish : (∑ s, E s) = 0 := by
      rw [scalar (∑ s, E s)]
      simpa [Matrix.sum_apply] using entry
    rw [vanish]
    simp [Chain.translationSum]
  | succ k ih =>
    intro N₀ room positive E zero N fits
    have top := (assemble_lower_iff b hu room E).mp (zero ▸ Submodule.zero_mem _)
    have parts (s : Fin N₀) := split hu (E s) (top s)
    let F : Density d N₀ k := fun s =>
      dropFirst b unit (E ((next N₀).symm s)) + dropLast b unit (E s)
    have same : assemble (by omega : k ≤ N₀) F = 0 := by
      rw [← zero]
      conv_rhs => rw [show E = fun s =>
        Op.embed (within 1 (by omega : 1 + k ≤ k + 1)) (dropFirst b unit (E s)) +
          Op.embed (within 0 (by omega : 0 + k ≤ k + 1)) (dropLast b unit (E s)) from
        funext parts]
      change _ = assemble _ ((fun s => Op.embed _ (dropFirst b unit (E s))) +
        fun s => Op.embed _ (dropLast b unit (E s)))
      rw [map_add, assemble_within_one, assemble_within_zero, ← map_add]
      rfl
    have shorter := ih (by omega) positive F same (by omega : k ≤ N)
    have totalF : (∑ s, F s) = dropFirst b unit (∑ s, E s) + dropLast b unit (∑ s, E s) := by
      simp only [F, Finset.sum_add_distrib, map_sum]
      rw [(next N₀).symm.sum_comp fun s => dropFirst b unit (E s)]
    have topTotal (v : Fin (k + 1) → α) (first : v 0 ≠ unit) (last : v (Fin.last k) ≠ unit) :
        coeff b v (∑ s, E s) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun s _ => top s v first last
    rw [split hu (∑ s, E s) topTotal, translationSum_add, translationSum_within_one,
      translationSum_within_zero, ← translationSum_add, ← totalF]
    exact shorter

end Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition
