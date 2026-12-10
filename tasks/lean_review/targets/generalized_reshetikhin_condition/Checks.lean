import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Examples
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation

open Lean4QIntegrability Lean4QIntegrability.GeneralizedReshetikhinCondition
open HokkyoNonintegrability (TranslationInvariant)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
namespace ReviewChecks

def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  let V := Fin H.dim
  let project := fun (h : Op V (Fin 2)) (x y : Fin 2 → V) =>
    h x y
    - (if x 1 = y 1 then (∑ t : V, h ![x 0, t] ![y 0, t]) / (H.dim : ℂ) else 0)
    - (if x 0 = y 0 then (∑ t : V, h ![t, x 1] ![t, y 1]) / (H.dim : ℂ) else 0)
    + (if x = y then (∑ s : V, ∑ t : V, h ![s, t] ![s, t]) / (H.dim : ℂ) ^ 2 else 0)
  2 ≤ H.dim ∧
  (∀ (M : ℕ), ∃ (N : ℕ), N ∈ H.sizes ∧ M ≤ N) ∧
  (∀ (N : ℕ) (hN : N ∈ H.sizes), Matrix.IsHermitian (H.hamiltonian N hN)) ∧
  (∀ (N : ℕ) (hN : N ∈ H.sizes), H.hamiltonian N hN ∈ Chain.rangeLE V .periodic N 2) ∧
  (∃ (h : Op V (Fin 2)), Matrix.IsHermitian h ∧
    (∀ (N : ℕ) (hN : N ∈ H.sizes) (h₂ : 2 ≤ N), H.hamiltonian N hN = Chain.translationSum .periodic h₂ h) ∧
    (project h : Op V (Fin 2)) ≠ 0)

-- The independently signed term names the threshold proof even though its type carries the bound.
set_option linter.unusedVariables false in
def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  let V := Fin H.dim
  ∀ (h : Op V (Fin 2)), Matrix.IsHermitian h →
    (∀ (N : ℕ) (hN : N ∈ H.sizes) (h₂ : 2 ≤ N), H.hamiltonian N hN = Chain.translationSum .periodic h₂ h) →
    let p : Op V (Fin 2) := fun x y =>
      h x y
      - (if x 1 = y 1 then (∑ t : V, h ![x 0, t] ![y 0, t]) / (H.dim : ℂ) else 0)
      - (if x 0 = y 0 then (∑ t : V, h ![t, x 1] ![t, y 1]) / (H.dim : ℂ) else 0)
      + (if x = y then (∑ s : V, ∑ t : V, h ![s, t] ![s, t]) / (H.dim : ℂ) ^ 2 else 0)
    ∃ (A : Op V (Fin 2)), Matrix.IsHermitian A ∧
      ∃ (B : ℕ), 6 ≤ B ∧
        ∀ (N : ℕ) (hN : N ∈ H.sizes) (hBN : B ≤ N),
          ∀ (h₂ : 2 ≤ N),
            let bond := fun (j : Fin N) => Op.embed (Chain.shift j h₂) p
            let Q : Op V (Fin N) := Complex.I • (∑ j : Fin N, (bond j * bond (Chain.offset j 1) - bond (Chain.offset j 1) * bond j)) + Chain.translationSum .periodic h₂ A
            (Q ∈ Chain.rangeLE V .periodic N 3 ∧ Q ∉ Chain.rangeLE V .periodic N 2) ∧ Commute (H.hamiltonian N hN) Q

private theorem rangeAtOne {d : ℕ} (X : Op (Fin d) (Fin 1)) :
    X ∈ Chain.rangeLE (Fin d) .periodic 1 2 := by
  let e := Chain.shift (0 : Fin 1) (le_refl 1)
  have he := embed_eq_self e (fun i => Subsingleton.elim _ _) X
  rw [← he]
  exact Chain.embed_shift_mem_rangeLE (le_refl 1) (by decide)
    (show (0 : Fin 1) ∈ Boundary.periodic.starts 1 1 by simp [Boundary.starts]) X

private theorem bondSumInvariant {d N : ℕ} (hN : 2 ≤ N) (h : Op (Fin d) (Fin 2)) :
    TranslationInvariant (Chain.translationSum .periodic hN h) := by
  let ρ := rot N 1
  let f := fun j : Fin N => Op.embed (Chain.shift j hN) h
  have surj : Function.Surjective ρ := Finite.surjective_of_injective ρ.injective
  let perm := Equiv.ofBijective ρ ⟨ρ.injective, surj⟩
  have entry (j : Fin N) : Op.embed ρ (f j) = f (ρ j) := by
    change Op.embed (rot N 1) (Op.embed (Chain.shift j hN) h) =
      Op.embed (Chain.shift (Chain.offset j 1) hN) h
    rw [Op.embed_embed, shift_trans_rot]
  have fixed : Op.embed ρ (∑ j, f j) = ∑ j, f j := by
    rw [Op.embed_sum]
    simp only [entry]
    exact Equiv.sum_comp perm f
  intro s t
  change (∑ j, f j) (s ∘ ρ) (t ∘ ρ) = (∑ j, f j) s t
  have output := congrArg (fun A : Op (Fin d) (Fin N) => A s t) fixed
  simpa only [Op.embed_apply, ite_eq_left (show ∀ i, (∀ a, ρ a ≠ i) → s i = t i from
    fun i hi => by obtain ⟨a, ha⟩ := surj i; exact (hi a ha).elim)] using output


private theorem densityInvariant {H : ChainFamily .periodic} {h : Op (Fin H.dim) (Fin 2)}
    (density : ReshetikhinCondition.IsBondDensity H h) (N : ℕ) (hN : N ∈ H.sizes) :
    TranslationInvariant (H.hamiltonian N hN) := by
  by_cases h₂ : 2 ≤ N
  · rw [← density.2 N hN h₂]
    exact bondSumInvariant h₂ h
  · have hp := H.positive N hN
    obtain rfl : N = 1 := by omega
    intro s t
    have fixed (v : Fin 1 → Fin H.dim) : (fun j => v (Chain.offset j 1)) = v :=
      funext fun j => congrArg v (Subsingleton.elim _ _)
    rw [fixed s, fixed t]

private theorem densityLocal {H : ChainFamily .periodic} {h : Op (Fin H.dim) (Fin 2)}
    (density : ReshetikhinCondition.IsBondDensity H h) (N : ℕ) (hN : N ∈ H.sizes) :
    H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 := by
  by_cases h₂ : 2 ≤ N
  · rw [← density.2 N hN h₂]
    exact Chain.translationSum_mem_rangeLE h₂ (le_refl 2) h
  · have hp := H.positive N hN
    obtain rfl : N = 1 := by omega
    exact rangeAtOne _

private theorem chargeEq {d N : ℕ} (u A : Op (Fin d) (Fin 2)) (h₃ : 3 ≤ N) :
    charge h₃ u A =
      let h₂ := (by decide : 2 ≤ 3).trans h₃
      let bond := fun j : Fin N => Op.embed (Chain.shift j h₂) u
      Complex.I • (∑ j : Fin N, (bond j * bond (Chain.offset j 1) -
        bond (Chain.offset j 1) * bond j)) + Chain.translationSum .periodic h₂ A := by
  rw [charge, Results.XXZ.NoHigherLocalCharges.ZeroField.translationSum_lie_bonds
    ((by decide : 2 ≤ 3).trans h₃) h₃]
  rfl


private theorem tracePairs {d : ℕ} (h : Op (Fin d) (Fin 2)) :
    h.trace = ∑ s : Fin d, ∑ t : Fin d, h ![s,t] ![s,t] := by
  let e := (finTwoArrowEquiv (Fin d)).symm
  rw [Matrix.trace, ← Equiv.sum_comp e h.diag, Fintype.sum_prod_type]
  rfl

private theorem strictPartEntry {d : ℕ} (h : Op (Fin d) (Fin 2)) (x y : Fin 2 → Fin d) :
    strictPart h x y =
      h x y
      - (if x 1 = y 1 then (∑ t : Fin d, h ![x 0,t] ![y 0,t]) / (d : ℂ) else 0)
      - (if x 0 = y 0 then (∑ t : Fin d, h ![t,x 1] ![t,y 1]) / (d : ℂ) else 0)
      + (if x = y then (∑ s : Fin d, ∑ t : Fin d, h ![s,t] ![s,t]) / (d : ℂ) ^ 2 else 0) := by
  classical
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Op.site,
    Op.tensor_apply, Fin.prod_univ_two, Function.update_self, Matrix.of_apply,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply, smul_eq_mul]
  rw [tracePairs]
  split_ifs <;> simp_all [div_eq_mul_inv, mul_comm]

theorem applicableIff (H : ChainFamily .periodic) : criterion.applicable H ↔ refApplicable H := by
  constructor
  · rintro ⟨dim, unbounded, symm, h, density, nz⟩
    refine ⟨dim, unbounded, fun N hN => (symm N hN).1, densityLocal density,
      h, density.1, fun N hN h₂ => (density.2 N hN h₂).symm, ?_⟩
    intro zero
    apply nz
    ext x y
    simpa only [strictPartEntry, Matrix.zero_apply, Pi.zero_apply] using congrFun (congrFun zero x) y
  · rintro ⟨dim, unbounded, herm, _, h, hHerm, hs, nz⟩
    have density : ReshetikhinCondition.IsBondDensity H h :=
      ⟨hHerm, fun N hN h₂ => (hs N hN h₂).symm⟩
    refine ⟨dim, unbounded, fun N hN => ⟨herm N hN, densityInvariant density N hN⟩, h, density, ?_⟩
    intro zero
    apply nz
    funext x y
    simpa only [strictPartEntry, Matrix.zero_apply, Pi.zero_apply] using congrFun (congrFun zero x) y

theorem propertyIff (H : ChainFamily .periodic) : criterion.property H ↔ refProperty H := by
  constructor
  · intro test h herm sums
    obtain ⟨A, hA, B, h₆, test⟩ := test h ⟨herm, fun N hn hb => (sums N hn hb).symm⟩
    refine ⟨A, hA, B, h₆, fun N hN hB h₂ => ?_⟩
    obtain ⟨range, exactRange, comm⟩ := test N hN hB
    simpa only [← strictPartEntry, chargeEq] using And.intro (And.intro range exactRange) comm
  · intro test h density
    obtain ⟨A, hA, B, h₆, test⟩ := test h density.1 (fun N hN h₂ => (density.2 N hN h₂).symm)
    refine ⟨A, hA, B, h₆, fun N hN hB => ?_⟩
    obtain ⟨⟨range, exactRange⟩, comm⟩ := test N hN hB ((by decide : 2 ≤ 6).trans (h₆.trans hB))
    simpa only [← strictPartEntry, chargeEq] using And.intro range (And.intro exactRange comm)

end ReviewChecks
