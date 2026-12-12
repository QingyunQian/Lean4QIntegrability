module

public import Lean4QIntegrability.Tasks.XXZ.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Examples
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Coefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The zero-field periodic XXZ chain satisfies the generalized Reshetikhin condition at every
real anisotropy `Δ`, taking zero two-site correction (`A = 0`) and threshold `B = 6`.

Any bond density `h` generating the periodic Hamiltonian agrees with
`density Δ = X ⊗ X + Y ⊗ Y + Δ Z ⊗ Z` on every two-site Pauli word without identity factors,
read off at chain length `N = 3`. Consequently `strictPart h = density Δ`, and the uncorrected
charge reduces to `i ∑_j [b_j, b_{j+1}]`, reusing the conservation and range-three lower bound
from `Results.XXZ.NoHigherLocalCharges.ZeroField`. -/

namespace Lean4QIntegrability.Results.XXZ.GeneralizedReshetikhinCondition

open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart of_uncorrected)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField

private theorem expand_pauli (X : Op (Fin 2) (Fin 2)) :
    X = ∑ w : PauliWord 2, w.coeff X • w.matrix := by
  have hmem : X ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all 2]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    rw [Finset.sum_eq_single v]
    · simp [PauliWord.coeff_matrix]
    · intro w _ hw
      simp [PauliWord.coeff_matrix, hw]
    · intro h
      exact absurd (Finset.mem_univ v) h
  · simp [PauliWord.coeff]
  · intro x y _ _ hx hy
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [PauliWord.coeff_add, add_smul]
  · intro c x _ hx
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [PauliWord.coeff_smul, smul_smul]

private theorem strictPart_add (A B : Op (Fin 2) (Fin 2)) :
    strictPart (A + B) = strictPart A + strictPart B := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_add,
    Finset.sum_add_distrib, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_smul (c : ℂ) (A : Op (Fin 2) (Fin 2)) :
    strictPart (c • A) = c • strictPart A := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_smul,
    ← Finset.mul_sum, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_zero : strictPart (0 : Op (Fin 2) (Fin 2)) = 0 := by
  simpa using strictPart_smul 0 0

private theorem strictPart_sum {ι : Type*} (s : Finset ι) (f : ι → Op (Fin 2) (Fin 2)) :
    strictPart (∑ i ∈ s, f i) = ∑ i ∈ s, strictPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [strictPart_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, strictPart_add, ih]

private theorem trace_pauli (a : Pauli) : a.matrix.trace = if a = .I then 2 else 0 := by
  cases a <;> simp [Pauli.matrix, Matrix.trace, Fin.sum_univ_two]

private theorem pauli_matrix_eq_one_of_I : Pauli.I.matrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

private theorem strictPart_pauli (v : PauliWord 2) :
    strictPart v.matrix = if v 0 ≠ .I ∧ v 1 ≠ .I then v.matrix else 0 := by
  have htr₂ : (Matrix.of fun x y : Fin 2 => ∑ z : Fin 2, v.matrix ![x, z] ![y, z]) =
      (v 1).matrix.trace • (v 0).matrix := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, PauliWord.matrix, PauliString.toOp,
      Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have htr₁ : (Matrix.of fun x y : Fin 2 => ∑ z : Fin 2, v.matrix ![z, x] ![z, y]) =
      (v 0).matrix.trace • (v 1).matrix := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, PauliWord.matrix, PauliString.toOp,
      Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have htr : v.matrix.trace = (v 0).matrix.trace * (v 1).matrix.trace := by
    have := PauliWord.trace_matrix v
    simp only [trace_pauli]
    by_cases h0 : v 0 = .I <;> by_cases h1 : v 1 = .I
    · have hall : ∀ i : Fin 2, v i = .I := fun i => by fin_cases i <;> assumption
      simp [this, hall]
      norm_num
    · have hne : ¬ ∀ i : Fin 2, v i = .I := fun h => h1 (h 1)
      simp [this, hne, h1]
    · have hne : ¬ ∀ i : Fin 2, v i = .I := fun h => h0 (h 0)
      simp [this, hne, h0]
    · have hne : ¬ ∀ i : Fin 2, v i = .I := fun h => h0 (h 0)
      simp [this, hne, h0]
  have hsite0 : v 1 = .I → Op.site (v 0).matrix (0 : Fin 2) = v.matrix := by
    intro h1
    ext s t
    simp [Op.site, Op.tensor_apply, PauliWord.matrix, PauliString.toOp, Fin.prod_univ_two, h1,
      pauli_matrix_eq_one_of_I]
  have hsite1 : v 0 = .I → Op.site (v 1).matrix (1 : Fin 2) = v.matrix := by
    intro h0
    ext s t
    simp [Op.site, Op.tensor_apply, PauliWord.matrix, PauliString.toOp, Fin.prod_univ_two, h0,
      pauli_matrix_eq_one_of_I]
  have hone : v 0 = .I → v 1 = .I → (1 : Op (Fin 2) (Fin 2)) = v.matrix := by
    intro h0 h1
    ext s t
    simp only [Matrix.one_apply, PauliWord.matrix, PauliString.toOp, Op.tensor_apply,
      Fin.prod_univ_two, h0, h1, pauli_matrix_eq_one_of_I]
    by_cases hs : s = t
    · subst hs; simp
    · have : ¬ (s 0 = t 0 ∧ s 1 = t 1) := fun ⟨e0, e1⟩ =>
        hs (funext fun i => by match i with | 0 => exact e0 | 1 => exact e1)
      by_cases e0 : s 0 = t 0
      · have e1 : s 1 ≠ t 1 := fun e1 => this ⟨e0, e1⟩
        simp [hs, e0, e1]
      · simp [hs, e0]
  have hsmul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
      Op.site (c • M) i = c • Op.site M i := by
    ext s t
    fin_cases i <;>
      simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_assoc, mul_left_comm]
  unfold strictPart
  dsimp only
  rw [htr₂, htr₁, htr, trace_pauli (v 0), trace_pauli (v 1), hsmul, hsmul]
  by_cases h0 : v 0 = .I <;> by_cases h1 : v 1 = .I
  · rw [ite_eq_left h0, ite_eq_left h1, hsite0 h1, hsite1 h0, hone h0 h1,
      ite_eq_right (by tauto)]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [ite_eq_left h0, ite_eq_right h1, hsite1 h0, ite_eq_right (by tauto)]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [ite_eq_right h0, ite_eq_left h1, hsite0 h1, ite_eq_right (by tauto)]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  · simp [h0, h1]

private theorem strictPart_density (Δ : ℝ) : strictPart (density Δ) = density Δ := by
  simp only [density, strictPart_add, strictPart_smul, bondPair, strictPart_pauli]
  simp

private theorem strictPart_density_ne_zero (Δ : ℝ) : strictPart (density Δ) ≠ 0 := by
  intro h
  have hc := congrArg (PauliWord.coeff (fun _ : Fin 2 => Pauli.X)) h
  rw [strictPart_density, density, PauliWord.coeff_add, PauliWord.coeff_add,
    PauliWord.coeff_smul, bondPair, bondPair, bondPair,
    PauliWord.coeff_matrix, PauliWord.coeff_matrix, PauliWord.coeff_matrix] at hc
  have h0 : PauliWord.coeff (fun _ : Fin 2 => Pauli.X) 0 = 0 := by simp [PauliWord.coeff]
  have hxy : (fun _ : Fin 2 => Pauli.X) ≠ (fun _ : Fin 2 => Pauli.Y) := by decide
  have hxz : (fun _ : Fin 2 => Pauli.X) ≠ (fun _ : Fin 2 => Pauli.Z) := by decide
  simp [h0, hxy, hxz] at hc

private theorem full_coeff_of_translationSum_three (A : Op (Fin 2) (Fin 2)) (w : PauliWord 2)
    (hw : ∀ d : Fin 2, w d ≠ .I) :
    (placed (0 : Fin 3) w).coeff (Chain.translationSum .periodic (by decide : 2 ≤ 3) A) =
      w.coeff A := by
  conv_lhs => rw [expand_pauli A]
  simp only [Chain.translationSum, Boundary.starts, Op.embed_sum, Op.embed_smul,
    embed_shift_word]
  rw [Finset.sum_comm, PauliWord.coeff_sum]
  rw [Finset.sum_eq_single w]
  · rw [← Finset.smul_sum, PauliWord.coeff_smul,
      coeff_sum_placed_self (by decide) (by decide) rfl hw, mul_one]
  · intro v _ hvw
    rw [← Finset.smul_sum, PauliWord.coeff_smul]
    by_cases hv : ∀ d : Fin 2, v d ≠ .I
    · rw [coeff_sum_placed_ne (by decide) (by decide) rfl hv hvw.symm, mul_zero]
    · suffices h0 : (placed (0 : Fin 3) w).coeff (∑ j : Fin 3, (placed j v).matrix) = 0 by
        rw [h0, mul_zero]
      rw [PauliWord.coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [PauliWord.coeff_matrix]
      have hne : placed (0 : Fin 3) w ≠ placed j v := by
        intro heq
        have hcount (u : PauliWord 2) (s : Fin 3) :
            (Finset.univ.filter fun k : Fin 3 => placed s u k ≠ .I).card =
              (Finset.univ.filter fun d : Fin 2 => u d ≠ .I).card := by
          have hs0 : Chain.offset s 0 = s := by fin_cases s <;> decide
          have hs01 : Chain.offset s 1 ≠ s := by fin_cases s <;> decide
          refine Finset.card_bij (fun k _ => if k = s then (0 : Fin 2) else 1) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            by_cases hks : k = s
            · rw [ite_eq_left hks]
              rw [hks] at hk
              have hat := placed_at s u (by decide) 0
              rw [Fin.val_zero, hs0] at hat
              exact hat ▸ hk
            · rw [ite_eq_right hks]
              by_cases hk1 : k = Chain.offset s 1
              · rw [hk1] at hk
                have hat := placed_at s u (by decide) 1
                simpa using hat ▸ hk
              · exfalso
                exact hk (placed_miss s u k fun d hd => by
                  fin_cases d
                  · exact hks (by simpa [Chain.shift_apply, hs0] using hd)
                  · exact hk1 (by simpa [Chain.shift_apply] using hd))
          · intro k₁ hk₁ k₂ hk₂ he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
            have hmem (k : Fin 3) (hk : placed s u k ≠ .I) : k = s ∨ k = Chain.offset s 1 := by
              by_contra hneither
              push Not at hneither
              exact hk (placed_miss s u k fun d hd => by
                fin_cases d
                · exact hneither.1 (by simpa [Chain.shift_apply, hs0] using hd)
                · exact hneither.2 (by simpa [Chain.shift_apply] using hd))
            rcases hmem k₁ hk₁ with e1 | e1 <;> rcases hmem k₂ hk₂ with e2 | e2
            · exact e1.trans e2.symm
            · simp [e1, e2, hs01] at he
            · simp [e1, e2, hs01] at he
            · exact e1.trans e2.symm
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
            refine ⟨Chain.offset s d.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [placed_at s u (by decide) d]
              exact hd
            · match d with
              | 0 => simp [hs0]
              | 1 => simp [hs01]
        have hc := congrArg (fun f : PauliWord 3 => (Finset.univ.filter fun k => f k ≠ .I).card) heq
        rw [hcount w 0, hcount v j] at hc
        have hw2 : (Finset.univ.filter fun d : Fin 2 => w d ≠ .I).card = 2 := by
          rw [Finset.filter_true_of_mem fun d _ => hw d]; decide
        push Not at hv
        obtain ⟨d, hd⟩ := hv
        have hvlt : (Finset.univ.filter fun d' : Fin 2 => v d' ≠ .I).card < 2 :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨d, Finset.mem_univ d, not_not.mpr hd⟩)
        omega
      simp [hne]
  · intro h
    exact absurd (Finset.mem_univ w) h

private theorem strictPart_eq_density {p : XXZ.Parameters} (hp : XXZ.zeroField p)
    {h : Op (Fin 2) (Fin 2)} (hdens : ReshetikhinCondition.IsBondDensity (XXZ.periodic.family p) h) :
    strictPart h = density p.Δ := by
  have hgen : Chain.translationSum .periodic (by decide : 2 ≤ 3) h =
      XXZ.hamiltonian .periodic p 3 := hdens.2 3 (by change 1 ≤ 3; decide) (by decide)
  have h3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) h =
      Chain.translationSum .periodic (by decide : 2 ≤ 3) (density p.Δ) :=
    hgen.trans (hamiltonian_eq_translationSum hp (by decide : 2 ≤ 3))
  rw [expand_pauli h, ← strictPart_density p.Δ, expand_pauli (density p.Δ), strictPart_sum,
    strictPart_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [strictPart_smul, strictPart_smul, strictPart_pauli]
  split_ifs with hw
  · have hfull : ∀ d : Fin 2, w d ≠ .I := fun d => by match d with | 0 => exact hw.1 | 1 => exact hw.2
    have hc := congrArg (placed (0 : Fin 3) w).coeff h3
    rw [full_coeff_of_translationSum_three h w hfull,
      full_coeff_of_translationSum_three (density p.Δ) w hfull] at hc
    rw [hc]
  · simp

private theorem offset_self_N {N : ℕ} (i : Fin N) : Chain.offset i N = i :=
  Fin.ext (by simp [Chain.offset_val, Nat.mod_eq_of_lt i.isLt])

private theorem hamiltonian_translationInvariant {p : XXZ.Parameters} (hp : XXZ.zeroField p)
    {N : ℕ} (hN : 1 ≤ N) :
    HokkyoNonintegrability.TranslationInvariant (XXZ.hamiltonian .periodic p N) := by
  intro s t
  by_cases h₂ : 2 ≤ N
  · rw [hamiltonian_eq_translationSum hp h₂]
    simp only [Chain.translationSum, Boundary.starts, Matrix.sum_apply]
    let step : Fin N ≃ Fin N :=
      { toFun := fun j => Chain.offset j 1
        invFun := fun j => Chain.offset j (N - 1)
        left_inv := fun j => by
          dsimp
          rw [offset_add, Nat.add_sub_cancel' hN, offset_self_N]
        right_inv := fun j => by
          dsimp
          rw [offset_add, Nat.sub_add_cancel hN, offset_self_N] }
    refine Fintype.sum_equiv step _ _ fun j => ?_
    change Op.embed (Chain.shift j h₂) (density p.Δ)
        (fun k => s (Chain.offset k 1)) (fun k => t (Chain.offset k 1)) =
      Op.embed (Chain.shift (Chain.offset j 1) h₂) (density p.Δ) s t
    simp only [Op.embed_apply]
    have hcomp (u : Fin N → Fin 2) :
        (fun k => u (Chain.offset k 1)) ∘ Chain.shift j h₂ =
          u ∘ Chain.shift (Chain.offset j 1) h₂ := by
      funext a
      simp only [Function.comp_apply, Chain.shift_apply, offset_add, add_comm 1 a.val]
    have hiff :
        (∀ i : Fin N, (∀ a : Fin 2, Chain.shift j h₂ a ≠ i) →
          s (Chain.offset i 1) = t (Chain.offset i 1)) ↔
        (∀ i : Fin N, (∀ a : Fin 2, Chain.shift (Chain.offset j 1) h₂ a ≠ i) → s i = t i) := by
      constructor
      · intro h i hi
        have := h (Chain.offset i (N - 1)) fun a ha => by
          apply hi a
          have h1 := congrArg (fun x => Chain.offset x 1) ha
          simpa [Chain.shift_apply, offset_add, add_comm 1 a.val,
            Nat.sub_add_cancel hN, offset_self_N] using h1
        simpa [offset_add, Nat.sub_add_cancel hN, offset_self_N] using this
      · intro h i hi
        apply h (Chain.offset i 1) fun a ha => by
          apply hi a
          exact (offset_start_injective 1 _ _).mp (by
            simpa [Chain.shift_apply, offset_add, add_comm a.val 1] using ha)
    by_cases hc : ∀ i : Fin N, (∀ a : Fin 2, Chain.shift (Chain.offset j 1) h₂ a ≠ i) → s i = t i
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, hcomp s, hcomp t]
    · rw [ite_eq_right fun h' => hc (hiff.mp h'), ite_eq_right hc]
  · obtain rfl : N = 1 := by omega
    have hfix (u : Fin 1 → Fin 2) : (fun j : Fin 1 => u (Chain.offset j 1)) = u := by
      funext j
      fin_cases j
      rfl
    rw [hfix s, hfix t]

/-- The zero-field periodic XXZ chain satisfies the generalized Reshetikhin condition for every
real anisotropy `Δ`, with `A = 0` and `B = 6`. -/
public theorem periodicZeroField : Tasks.XXZ.GeneralizedReshetikhinCondition.periodic.zeroField where
  nonempty := ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl⟩
  applicable p hp := by
    refine ⟨le_rfl, fun m => ⟨m + 1, Nat.le_add_left 1 m, Nat.le_add_right m 1⟩,
      fun N hN => ⟨XXZ.hamiltonian_isHermitian .periodic p N, hamiltonian_translationInvariant hp hN⟩,
      density p.Δ, ⟨?_, fun N _ h₂ => (hamiltonian_eq_translationSum hp h₂).symm⟩,
      strictPart_density_ne_zero p.Δ⟩
    have hpair (a : Pauli) : (bondPair a).IsHermitian := by
      rw [Matrix.IsHermitian, bondPair, PauliWord.matrix, PauliString.toOp, Op.tensor_conjTranspose]
      congr 1
      funext _
      exact (Pauli.matrix_isHermitian a).eq
    exact ((hpair .X).add (hpair .Y)).add (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hpair .Z).eq]
      simp)
  satisfies p hp := by
    refine of_uncorrected fun (h : Op (Fin 2) (Fin 2)) hdens => ⟨6, le_rfl, fun N _ h₆ => ?_⟩
    have h₃ : 3 ≤ N := by omega
    have hstrict : strictPart h = density p.Δ := strictPart_eq_density hp hdens
    have hcharge : Complex.I • Chain.translationSum .periodic h₃
          ⁅ReshetikhinCondition.leftBond (strictPart h),
            ReshetikhinCondition.rightBond (strictPart h)⁆ =
        Chain.translationSum .periodic h₃ (chargeDensity p.Δ) := by
      rw [hstrict, translationSum_chargeDensity h₃ p.Δ]
    have hnot : Chain.translationSum .periodic h₃ (chargeDensity p.Δ) ∉
        Chain.rangeLE (Fin 2) .periodic N 2 := charge_not_mem_range_two (by omega : 4 ≤ N) p.Δ
    have hcomm : Commute (XXZ.hamiltonian .periodic p N)
        (Chain.translationSum .periodic h₃ (chargeDensity p.Δ)) := by
      rw [hamiltonian_eq_translationSum hp (by omega : 2 ≤ N), translationSum_chargeDensity]
      exact (commute_translationSum_lie_bonds (by omega : 4 ≤ N) (density_localIdentity p.Δ)).smul_right _
    exact hcharge ▸ ⟨hnot, hcomm⟩

end Lean4QIntegrability.Results.XXZ.GeneralizedReshetikhinCondition
