module

public import Lean4QIntegrability.Tasks.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The generalized Reshetikhin condition implies the existence of a self-adjoint local conserved
quantity of exact range three on periodic chains, taking the charge `Q_N^{(3)}(A)` directly. -/

namespace Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity

open ReshetikhinCondition (leftBond rightBond)
open GeneralizedReshetikhinCondition (strictPart charge)
open HokkyoNonintegrability (IsStrictPart Orthogonal)

private theorem sum_finTwo {α β : Type*} [Fintype α] [AddCommMonoid β]
    (f : (Fin 2 → α) → β) :
    ∑ s : Fin 2 → α, f s = ∑ x : α, ∑ y : α, f ![x, y] := by
  let e : (Fin 2 → α) ≃ α × α :=
    { toFun := fun s => (s 0, s 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun s => by funext i; match i with | 0 => rfl | 1 => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact (Fintype.sum_equiv e f (fun p => f ![p.1, p.2]) fun s => by
    dsimp [e]; congr 1; exact (e.left_inv s).symm).trans (Fintype.sum_prod_type _)

private theorem site_eq_embed {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin 2) :
    Op.site M i = Op.embed (Chain.shift i (by decide : 1 ≤ 2))
      (Matrix.of fun s t : Fin 1 → Fin d => M (s 0) (t 0)) := by
  have hshift : ∀ a : Fin 1, Chain.shift i (by decide : 1 ≤ 2) a = i := by
    intro a
    match a, i with
    | 0, 0 => decide
    | 0, 1 => decide
  ext s t
  simp only [Op.site, Op.tensor_apply, Op.embed_apply, Matrix.of_apply, Fin.prod_univ_two,
    Function.comp_apply, hshift]
  match i with
  | 0 =>
    by_cases h1 : s 1 = t 1
    · have hc : ∀ k : Fin 2, (∀ _ : Fin 1, (0 : Fin 2) ≠ k) → s k = t k := by
        intro k hk; match k with | 0 => exact absurd rfl (hk 0) | 1 => exact h1
      simp only [h1, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.one_apply_eq, mul_one]
      split_ifs
      rfl
    · have hc : ¬ ∀ k : Fin 2, (∀ _ : Fin 1, (0 : Fin 2) ≠ k) → s k = t k := fun h =>
        h1 (h 1 fun _ => by decide)
      simp only [hc, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.one_apply_ne h1, mul_zero, ↓reduceIte]
  | 1 =>
    by_cases h0 : s 0 = t 0
    · have hc : ∀ k : Fin 2, (∀ _ : Fin 1, (1 : Fin 2) ≠ k) → s k = t k := by
        intro k hk; match k with | 0 => exact h0 | 1 => exact absurd rfl (hk 0)
      simp only [h0, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_eq, one_mul]
      split_ifs
      rfl
    · have hc : ¬ ∀ k : Fin 2, (∀ _ : Fin 1, (1 : Fin 2) ≠ k) → s k = t k := fun h =>
        h0 (h 0 fun _ => by decide)
      simp only [hc, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne h0, zero_mul, ↓reduceIte]

private theorem site_apply_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x₁ x₂ y₁ y₂ : Fin d) :
    Op.site M (0 : Fin 2) ![x₁, x₂] ![y₁, y₂] = if x₂ = y₂ then M x₁ y₁ else 0 := by
  simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply]

private theorem site_apply_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x₁ x₂ y₁ y₂ : Fin d) :
    Op.site M (1 : Fin 2) ![x₁, x₂] ![y₁, y₂] = if x₁ = y₁ then M x₂ y₂ else 0 := by
  simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply]

private theorem one_apply_finTwo {d : ℕ} (x₁ x₂ y₁ y₂ : Fin d) :
    (1 : Op (Fin d) (Fin 2)) ![x₁, x₂] ![y₁, y₂] = if x₁ = y₁ ∧ x₂ = y₂ then 1 else 0 := by
  simp only [Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h1, h2⟩; subst h1 h2; rfl

private theorem partialTrace₂_strictPart {d : ℕ} (hd : 2 ≤ d) (h : Op (Fin d) (Fin 2))
    (x y : Fin d) : ∑ z : Fin d, strictPart h ![x, z] ![y, z] = 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : ∑ z : Fin d, ∑ a : Fin d, h ![a, z] ![a, z] = h.trace := by
    rw [Finset.sum_comm]
    simpa [Matrix.trace, Matrix.diag_apply] using (sum_finTwo (fun s => h s s)).symm
  by_cases hxy : x = y
  · subst hxy
    simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      site_apply_zero, site_apply_one, one_apply_finTwo, ↓reduceIte, true_and, Matrix.of_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, htr]
    field_simp [hd0]
    ring
  · simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      site_apply_zero, site_apply_one, one_apply_finTwo, ↓reduceIte, hxy, false_and,
      Matrix.of_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, sub_zero,
      add_zero]
    field_simp [hd0]
    ring

private theorem partialTrace₁_strictPart {d : ℕ} (hd : 2 ≤ d) (h : Op (Fin d) (Fin 2))
    (x y : Fin d) : ∑ z : Fin d, strictPart h ![z, x] ![z, y] = 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : ∑ z : Fin d, ∑ a : Fin d, h ![z, a] ![z, a] = h.trace := by
    simpa [Matrix.trace, Matrix.diag_apply] using (sum_finTwo (fun s => h s s)).symm
  by_cases hxy : x = y
  · subst hxy
    simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      site_apply_zero, site_apply_one, one_apply_finTwo, ↓reduceIte, and_true, Matrix.of_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, htr]
    field_simp [hd0]
    ring
  · simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      site_apply_zero, site_apply_one, one_apply_finTwo, ↓reduceIte, hxy, and_false,
      Matrix.of_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, sub_zero,
      add_zero]
    field_simp [hd0]
    ring

private theorem trace_strictPart {d : ℕ} (hd : 2 ≤ d) (h : Op (Fin d) (Fin 2)) :
    (strictPart h).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_finTwo]
  simp [partialTrace₂_strictPart hd h]

private theorem isStrictPart_strictPart {d : ℕ} (hd : 2 ≤ d) (h : Op (Fin d) (Fin 2)) :
    IsStrictPart h (strictPart h) := by
  refine ⟨?_, ?_⟩
  · have hmem (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin 2) :
        Op.site M i ∈ Chain.rangeLE (Fin d) .periodic 2 1 := by
      rw [site_eq_embed]
      exact Chain.embed_shift_mem_rangeLE (by decide) le_rfl (by simp [Boundary.starts]) _
    have hdiff : h - strictPart h =
        (d : ℂ)⁻¹ • Op.site (Matrix.of fun x y => ∑ z, h ![x, z] ![y, z]) 0 +
        (d : ℂ)⁻¹ • Op.site (Matrix.of fun x y => ∑ z, h ![z, x] ![z, y]) 1 -
        (h.trace / (d : ℂ) ^ 2) • 1 := by
      simp [strictPart]
      abel
    rw [hdiff]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _ 0)) (Submodule.smul_mem _ _ (hmem _ 1)))
      (Submodule.smul_mem _ _ Chain.one_mem_rangeLE)
  · intro T hT
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
    · rintro Q (rfl | ⟨m, hm, hm1, j, _, A, rfl⟩)
      · simp [Orthogonal, trace_strictPart hd h]
      · match m with
        | 0 =>
          have hconst : Op.embed (Chain.shift j hm) A = (A Fin.elim0 Fin.elim0) • 1 := by
            ext s t
            simp only [Op.embed_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
              mul_one, mul_zero]
            by_cases hst : s = t
            · subst hst
              simp only [implies_true, ↓reduceIte]
              congr 1 <;> funext a <;> exact a.elim0
            · have hc : ¬ ∀ i : Fin 2, (∀ a : Fin 0, Chain.shift j hm a ≠ i) → s i = t i :=
                fun h' => hst (funext fun i => h' i fun a => a.elim0)
              simp only [hc, hst, ↓reduceIte]
          rw [Orthogonal, hconst, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
            Matrix.conjTranspose_one, one_mul, trace_strictPart hd h, smul_zero]
        | 1 =>
          rw [Orthogonal, Op.embed_conjTranspose]
          let B : Matrix (Fin d) (Fin d) ℂ :=
            Matrix.of fun x y => A.conjTranspose (fun _ => x) (fun _ => y)
          have hB : Op.embed (Chain.shift j hm) A.conjTranspose = Op.site B j := by
            rw [site_eq_embed]
            congr 1
            ext s t
            simp only [B, Matrix.of_apply]
            congr 1 <;> funext k <;> fin_cases k <;> rfl
          rw [hB, Matrix.trace]
          simp only [Matrix.diag_apply, Matrix.mul_apply]
          rw [sum_finTwo]
          simp_rw [sum_finTwo]
          match j with
          | 0 =>
            simp only [site_apply_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
            calc
              ∑ x : Fin d, ∑ z : Fin d, ∑ y : Fin d, B x y * strictPart h ![y, z] ![x, z]
                  = ∑ x : Fin d, ∑ y : Fin d,
                      B x y * ∑ z : Fin d, strictPart h ![y, z] ![x, z] := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
              _ = 0 := by simp [partialTrace₂_strictPart hd h]
          | 1 =>
            simp only [site_apply_one, ite_mul, zero_mul]
            have hcollapse : ∀ z x : Fin d,
                (∑ a : Fin d, ∑ y : Fin d,
                  if z = a then B x y * strictPart h ![a, y] ![z, x] else 0) =
                ∑ y : Fin d, B x y * strictPart h ![z, y] ![z, x] := by
              intro z x
              simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
            simp_rw [hcollapse]
            calc
              ∑ z : Fin d, ∑ x : Fin d, ∑ y : Fin d, B x y * strictPart h ![z, y] ![z, x]
                  = ∑ x : Fin d, ∑ y : Fin d,
                      B x y * ∑ z : Fin d, strictPart h ![z, y] ![z, x] := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
              _ = 0 := by simp [partialTrace₁_strictPart hd h]
        | m + 2 => omega
    · simp [Orthogonal]
    · intro x y _ _ hx hy
      rw [Orthogonal] at hx hy ⊢
      rw [Matrix.conjTranspose_add, add_mul, Matrix.trace_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [Orthogonal] at hx ⊢
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]

private theorem site_conjTranspose {d N : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin N) :
    (Op.site M i).conjTranspose = Op.site M.conjTranspose i := by
  rw [Op.site, Op.tensor_conjTranspose, Op.site]
  congr 1
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

private theorem strictPart_isHermitian {d : ℕ} {h : Op (Fin d) (Fin 2)} (hh : h.IsHermitian) :
    (strictPart h).IsHermitian := by
  have htr₂ : (Matrix.of fun x y : Fin d => ∑ z : Fin d, h ![x, z] ![y, z]).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh.eq ![x, z]) ![y, z]
  have htr₁ : (Matrix.of fun x y : Fin d => ∑ z : Fin d, h ![z, x] ![z, y]).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh.eq ![z, x]) ![z, y]
  have htr : star h.trace = h.trace := by
    rw [← Matrix.trace_conjTranspose, hh.eq]
  rw [Matrix.IsHermitian, strictPart, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, site_conjTranspose, site_conjTranspose,
    hh.eq, htr₂.eq, htr₁.eq]
  simp [htr]

private theorem charge_isHermitian {d N : ℕ} (h₃ : 3 ≤ N) {u A : Op (Fin d) (Fin 2)}
    (hu : u.IsHermitian) (hA : A.IsHermitian) : (charge h₃ u A).IsHermitian := by
  have hcomm : (Complex.I • ⁅leftBond u, rightBond u⁆).IsHermitian := by
    have hl : (leftBond u).conjTranspose = leftBond u := by
      rw [leftBond, Op.embed_conjTranspose, hu.eq]
    have hr : (rightBond u).conjTranspose = rightBond u := by
      rw [rightBond, Op.embed_conjTranspose, hu.eq]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Ring.lie_def, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hl, hr]
    simp [sub_eq_add_neg, add_comm]
  have h1 := Chain.translationSum_isHermitian .periodic h₃ hcomm
  simp only [Chain.translationSum, Op.embed_smul, ← Finset.smul_sum] at h1
  have h2 := Chain.translationSum_isHermitian .periodic ((by decide : 2 ≤ 3).trans h₃) hA
  exact h1.add h2

/-- Every periodic chain family satisfying the generalized Reshetikhin condition admits a
self-adjoint local conserved quantity of exact range three beyond a uniform size threshold. -/
public theorem periodic :
    Tasks.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity.periodic := by
  intro H _ ⟨hdim, hunb, hsym, h, hdens, hne⟩ hSat
  refine ⟨⟨hdim, hunb, hsym, h, strictPart h, hdens, isStrictPart_strictPart hdim h, hne⟩, ?_⟩
  obtain ⟨A, hA, B, h₆, hcharge⟩ := hSat h hdens
  refine ⟨B, h₆, fun N hN hB => ?_⟩
  obtain ⟨hmem, hnot, hcomm⟩ := hcharge N hN hB
  exact ⟨charge ((by decide : 3 ≤ 6).trans (h₆.trans hB)) (strictPart h) A,
    charge_isHermitian _ (strictPart_isHermitian hdens.1) hA, ⟨hmem, hcomm⟩, hnot⟩

end Lean4QIntegrability.Results.Relations.GeneralizedReshetikhinConditionImpliesThreeLocalConservedQuantity
