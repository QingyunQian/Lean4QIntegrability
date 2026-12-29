module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases

/-! Proof that `ReshetikhinCondition` holds on the periodic `classicalDiagonal` subdomain of
`SpinOneNearestNeighbor`. Every bond and potential term is diagonal in the `Z` basis, so
adjacent canonical bond densities commute and the zero two-site operator witnesses the
Reshetikhin identity. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond of_commuting)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)

private abbrev Site := Spin.Mat 2

private theorem potential_hermitian (p : Parameters) : (potential p).IsHermitian := by
  rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq,
      Complex.star_def, Complex.conj_ofReal]

private noncomputable def canonDensity (p : Parameters) : Op (Fin 3) (Fin 2) :=
  bondDensity p + Op.site (potential p) 0

private theorem canonDensity_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (canonDensity p) := by
  constructor
  · apply Matrix.IsHermitian.add (bondDensity_isHermitian p)
    change (Op.site (potential p) (0 : Fin 2)).IsHermitian
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [Function.update, h, (potential_hermitian p).eq]
  · intro N _ hN
    change Chain.translationSum .periodic hN (bondDensity p + Op.site (potential p) 0) =
      hamiltonian .periodic p N
    simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib,
      hamiltonian, hN, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]

private theorem diag_gen2 : ∀ i j : Fin 3, i ≠ j → generator 2 i j = 0 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [generator, Spin.sz]

private theorem diag_gen4 : ∀ i j : Fin 3, i ≠ j → generator 4 i j = 0 := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [generator]

private theorem diag_bondDensity {p : Parameters} (hp : classicalDiagonal p) :
    ∀ s t : Fin 2 → Fin 3, s ≠ t → bondDensity p s t = 0 := by
  intro s t hst
  simp only [bondDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : (a = 2 ∨ a = 4) ∧ (b = 2 ∨ b = 4)
  · have hne : s 0 ≠ t 0 ∨ s 1 ≠ t 1 := by
      by_contra h
      push Not at h
      exact hst (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · have ha : generator a (s 0) (t 0) = 0 := by
        rcases hab.1 with rfl | rfl
        · exact diag_gen2 _ _ h0
        · exact diag_gen4 _ _ h0
      simp [ha]
    · have hb : generator b (s 1) (t 1) = 0 := by
        rcases hab.2 with rfl | rfl
        · exact diag_gen2 _ _ h1
        · exact diag_gen4 _ _ h1
      simp [hb]
  · simp [hp.1 a b hab]

private theorem diag_potential {p : Parameters} (hp : classicalDiagonal p) :
    ∀ i j : Fin 3, i ≠ j → potential p i j = 0 := by
  intro i j hij
  simp only [potential, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h2 : a = 2
  · subst h2; simp [diag_gen2 i j hij]
  · by_cases h4 : a = 4
    · subst h4; simp [diag_gen4 i j hij]
    · simp [hp.2 a h2 h4]

private theorem diag_canonDensity {p : Parameters} (hp : classicalDiagonal p) :
    ∀ s t : Fin 2 → Fin 3, s ≠ t → canonDensity p s t = 0 := by
  intro s t hst
  simp only [canonDensity, Matrix.add_apply, diag_bondDensity hp s t hst, zero_add,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  by_cases h0 : s 0 = t 0
  · have h1 : s 1 ≠ t 1 := fun h1 =>
      hst (funext fun i => by fin_cases i <;> [exact h0; exact h1])
    simp [Matrix.one_apply_ne h1]
  · simp [diag_potential hp (s 0) (t 0) h0]

private theorem diag_embed {m N : ℕ} {e : Fin m ↪ Fin N} {A : Op (Fin 3) (Fin m)}
    (hA : ∀ s t, s ≠ t → A s t = 0) :
    ∀ s t : Fin N → Fin 3, s ≠ t → Op.embed e A s t = 0 := by
  intro s t hst
  simp only [Op.embed_apply]
  split_ifs with hagree
  · apply hA
    intro heq
    apply hst
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun heq j
    · push Not at hi
      exact hagree i hi
  · rfl

private theorem commute_of_diag {ι : Type*}
    [Fintype ι] {A B : Matrix ι ι ℂ} (hA : ∀ i j, i ≠ j → A i j = 0)
    (hB : ∀ i j, i ≠ j → B i j = 0) :
    Commute A B := by
  classical
  have hAd : A = Matrix.diagonal (fun i => A i i) := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, hA i j h]
  have hBd : B = Matrix.diagonal (fun i => B i i) := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, hB i j h]
  rw [hAd, hBd, Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

public theorem periodicClassicalDiagonal :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.classicalDiagonal where
  nonempty := ⟨⟨0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  applicable (p : Parameters) _ :=
    ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      canonDensity p, canonDensity_isBondDensity p⟩
  satisfies (p : Parameters) hp :=
    of_commuting (canonDensity_isBondDensity p)
      (commute_of_diag (diag_embed (diag_canonDensity hp)) (diag_embed (diag_canonDensity hp)))

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
