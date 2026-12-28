module

public import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Basis-free three-site associative-algebra identities for the rank-one periodic
spin-one `ParametrizedReshetikhinCondition` obstruction.

Everything in this file holds for arbitrary matrices `Z V G : Matrix (Fin 3) (Fin 3) ℂ`
and scalar `c : ℂ`, without using `Z^3 = Z` or coordinate expansion. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)

noncomputable section

abbrev Site := Matrix (Fin 3) (Fin 3) ℂ
abbrev Bond := Op (Fin 3) (Fin 2)
abbrev Triple := Op (Fin 3) (Fin 3)

def t2 (A B : Site) : Bond := Op.tensor ![A, B]
def t3 (A B C : Site) : Triple := Op.tensor ![A, B, C]

/-! ### Basic tensor, bond, and commutator algebra -/

theorem t2_mul (A B C D : Site) : t2 A B * t2 C D = t2 (A * C) (B * D) := by
  rw [t2, t2, t2, Op.tensor_mul]; congr 1; funext i; fin_cases i <;> rfl

theorem t3_mul (A B C D E F : Site) : t3 A B C * t3 D E F = t3 (A * D) (B * E) (C * F) := by
  rw [t3, t3, t3, Op.tensor_mul]; congr 1; funext i; fin_cases i <;> rfl

theorem t2_one : t2 1 1 = (1 : Bond) := by
  ext s t
  simp only [t2, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply]
  by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1
  · have hst : s = t := funext fun i => by fin_cases i <;> assumption
    simp [hst]
  · have hst : s ≠ t := fun e => h1 (congrFun e 1)
    simp [hst, h1]
  · have hst : s ≠ t := fun e => h0 (congrFun e 0)
    simp [hst, h0]
  · have hst : s ≠ t := fun e => h0 (congrFun e 0)
    simp [hst, h0]

theorem t3_one : t3 1 1 1 = (1 : Triple) := by
  ext s t
  simp only [t3, Op.tensor_apply, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.one_apply]
  by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1 <;> by_cases h2 : s 2 = t 2
  · have hst : s = t := funext fun i => by fin_cases i <;> assumption
    simp [hst]
  · have hst : s ≠ t := fun e => h2 (congrFun e 2)
    simp [hst, h2]
  · have hst : s ≠ t := fun e => h1 (congrFun e 1)
    simp [hst, h1]
  · have hst : s ≠ t := fun e => h1 (congrFun e 1)
    simp [hst, h1]
  · have hst : s ≠ t := fun e => h0 (congrFun e 0)
    simp [hst, h0]
  · have hst : s ≠ t := fun e => h0 (congrFun e 0)
    simp [hst, h0]
  · have hst : s ≠ t := fun e => h0 (congrFun e 0)
    simp [hst, h0]
  · have hst : s ≠ t := fun e => h0 (congrFun e 0)
    simp [hst, h0]

theorem site0_eq_t2 (A : Site) : Op.site A (0 : Fin 2) = t2 A 1 := by
  ext s t; simp [Op.site, t2, Op.tensor_apply, Fin.prod_univ_two]

theorem site1_eq_t2 (A : Site) : Op.site A (1 : Fin 2) = t2 1 A := by
  ext s t; simp [Op.site, t2, Op.tensor_apply, Fin.prod_univ_two]

theorem t2_add_left (A B C : Site) : t2 (A + B) C = t2 A C + t2 B C := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two, add_mul]

theorem t2_add_right (A B C : Site) : t2 A (B + C) = t2 A B + t2 A C := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two, mul_add]

theorem t2_sub_left (A B C : Site) : t2 (A - B) C = t2 A C - t2 B C := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two, sub_mul]

theorem t2_sub_right (A B C : Site) : t2 A (B - C) = t2 A B - t2 A C := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two, mul_sub]

theorem t2_smul_left (r : ℂ) (A B : Site) : t2 (r • A) B = r • t2 A B := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two, mul_assoc]

theorem t2_smul_right (r : ℂ) (A B : Site) : t2 A (r • B) = r • t2 A B := by
  ext s t; simp [t2, Op.tensor_apply, Fin.prod_univ_two]; ring

theorem t3_add_left (A B C D : Site) : t3 (A + B) C D = t3 A C D + t3 B C D := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_add_mid (A B C D : Site) : t3 A (B + C) D = t3 A B D + t3 A C D := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_add_right (A B C D : Site) : t3 A B (C + D) = t3 A B C + t3 A B D := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_sub_left (A B C D : Site) : t3 (A - B) C D = t3 A C D - t3 B C D := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_sub_mid (A B C D : Site) : t3 A (B - C) D = t3 A B D - t3 A C D := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_sub_right (A B C D : Site) : t3 A B (C - D) = t3 A B C - t3 A B D := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_neg_left (A B C : Site) : t3 (-A) B C = -t3 A B C := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]

theorem t3_neg_mid (A B C : Site) : t3 A (-B) C = -t3 A B C := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]

theorem t3_neg_right (A B C : Site) : t3 A B (-C) = -t3 A B C := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]

theorem t3_smul_left (r : ℂ) (A B C : Site) : t3 (r • A) B C = r • t3 A B C := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_smul_mid (r : ℂ) (A B C : Site) : t3 A (r • B) C = r • t3 A B C := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_smul_right (r : ℂ) (A B C : Site) : t3 A B (r • C) = r • t3 A B C := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]; ring

theorem t3_zero_left (B C : Site) : t3 0 B C = 0 := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]

theorem t3_zero_mid (A C : Site) : t3 A 0 C = 0 := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]

theorem t3_zero_right (A B : Site) : t3 A B 0 = 0 := by
  ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]

theorem leftBond_t2 (A B : Site) : leftBond (t2 A B) = t3 A B 1 := by
  ext s t
  simp [leftBond, t2, t3, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.prod_univ_three,
    Chain.shift_apply, Chain.offset, Matrix.one_apply, Fin.forall_fin_succ]

theorem rightBond_t2 (A B : Site) : rightBond (t2 A B) = t3 1 A B := by
  ext s t
  simp [rightBond, t2, t3, Op.embed_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.prod_univ_three,
    Chain.shift_apply, Chain.offset, Matrix.one_apply, Fin.forall_fin_succ]

theorem leftBond_add (A B : Bond) : leftBond (A + B) = leftBond A + leftBond B := Op.embed_add _ A B
theorem rightBond_add (A B : Bond) : rightBond (A + B) = rightBond A + rightBond B := Op.embed_add _ A B
theorem leftBond_sub (A B : Bond) : leftBond (A - B) = leftBond A - leftBond B := Op.embed_sub _ A B
theorem rightBond_sub (A B : Bond) : rightBond (A - B) = rightBond A - rightBond B := Op.embed_sub _ A B
theorem leftBond_smul (r : ℂ) (A : Bond) : leftBond (r • A) = r • leftBond A := Op.embed_smul _ r A
theorem rightBond_smul (r : ℂ) (A : Bond) : rightBond (r • A) = r • rightBond A := Op.embed_smul _ r A
theorem leftBond_neg (A : Bond) : leftBond (-A) = -leftBond A := by
  simpa using leftBond_smul (-1) A
theorem rightBond_neg (A : Bond) : rightBond (-A) = -rightBond A := by
  simpa using rightBond_smul (-1) A
theorem leftBond_zero : leftBond (0 : Bond) = 0 := Op.embed_zero _
theorem rightBond_zero : rightBond (0 : Bond) = 0 := Op.embed_zero _
theorem leftBond_one : leftBond (1 : Bond) = 1 := by rw [← t2_one, leftBond_t2, t3_one]
theorem rightBond_one : rightBond (1 : Bond) = 1 := by rw [← t2_one, rightBond_t2, t3_one]
theorem leftBond_mul (A B : Bond) : leftBond (A * B) = leftBond A * leftBond B := Op.embed_mul _ A B
theorem rightBond_mul (A B : Bond) : rightBond (A * B) = rightBond A * rightBond B := Op.embed_mul _ A B
theorem leftBond_lie (A B : Bond) : leftBond ⁅A, B⁆ = ⁅leftBond A, leftBond B⁆ := by
  simp only [Ring.lie_def, leftBond_sub, leftBond_mul]
theorem rightBond_lie (A B : Bond) : rightBond ⁅A, B⁆ = ⁅rightBond A, rightBond B⁆ := by
  simp only [Ring.lie_def, rightBond_sub, rightBond_mul]

theorem leftBond_sum {ι : Type*} (s : Finset ι) (f : ι → Bond) :
    leftBond (∑ i ∈ s, f i) = ∑ i ∈ s, leftBond (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftBond_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, leftBond_add, ih]

theorem rightBond_sum {ι : Type*} (s : Finset ι) (f : ι → Bond) :
    rightBond (∑ i ∈ s, f i) = ∑ i ∈ s, rightBond (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rightBond_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rightBond_add, ih]

theorem lie_add_left {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel
theorem lie_add_right {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel
theorem lie_sub_left {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    ⁅A - B, C⁆ = ⁅A, C⁆ - ⁅B, C⁆ := by simp only [Ring.lie_def, sub_mul, mul_sub]; abel
theorem lie_sub_right {α : Type*} [Fintype α] (A B C : Matrix α α ℂ) :
    ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by simp only [Ring.lie_def, sub_mul, mul_sub]; abel
theorem lie_smul_left {α : Type*} [Fintype α] (r : ℂ) (A B : Matrix α α ℂ) :
    ⁅r • A, B⁆ = r • ⁅A, B⁆ := by simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem lie_smul_right {α : Type*} [Fintype α] (r : ℂ) (A B : Matrix α α ℂ) :
    ⁅A, r • B⁆ = r • ⁅A, B⁆ := by simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem lie_neg_left {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    ⁅-A, B⁆ = -⁅A, B⁆ := by simpa using lie_smul_left (-1) A B
theorem lie_neg_right {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    ⁅A, -B⁆ = -⁅A, B⁆ := by simpa using lie_smul_right (-1) A B
theorem lie_self_zero {α : Type*} [Fintype α] (A : Matrix α α ℂ) :
    ⁅A, A⁆ = 0 := by simp only [Ring.lie_def, sub_self]
theorem lie_one_left {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    ⁅(1 : Matrix α α ℂ), A⁆ = 0 := by simp only [Ring.lie_def, one_mul, mul_one, sub_self]
theorem lie_one_right {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    ⁅A, (1 : Matrix α α ℂ)⁆ = 0 := by simp only [Ring.lie_def, one_mul, mul_one, sub_self]
theorem lie_zero_left {α : Type*} [Fintype α] (A : Matrix α α ℂ) :
    ⁅(0 : Matrix α α ℂ), A⁆ = 0 := by simp only [Ring.lie_def, zero_mul, mul_zero, sub_self]
theorem lie_zero_right {α : Type*} [Fintype α] (A : Matrix α α ℂ) :
    ⁅A, (0 : Matrix α α ℂ)⁆ = 0 := by simp only [Ring.lie_def, zero_mul, mul_zero, sub_self]

theorem lie_sum_right {α ι : Type*} [Fintype α] (A : Matrix α α ℂ) (s : Finset ι)
    (f : ι → Matrix α α ℂ) : ⁅A, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅A, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lie_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lie_add_right, ih]

theorem lie_t3_left_right (A B C D : Site) :
    ⁅t3 A B 1, t3 1 C D⁆ = t3 A ⁅B, C⁆ D := by
  simp only [Ring.lie_def, t3_mul, mul_one, one_mul, t3_sub_mid]

theorem lie_t3_right_left (A B C D : Site) :
    ⁅t3 1 C D, t3 A B 1⁆ = t3 A ⁅C, B⁆ D := by
  simp only [Ring.lie_def, t3_mul, mul_one, one_mul, t3_sub_mid]

/-- Elementary matrix units on `Site`. -/
def Eij (i j : Fin 3) : Site := Matrix.single i j (1 : ℂ)

theorem bond_eq_sum_Eij (X : Bond) :
    X = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      X ![a, b] ![c, d] • t2 (Eij a c) (Eij b d) := by
  ext s t
  have hs : s = ![s 0, s 1] := funext fun i => by fin_cases i <;> rfl
  have ht : t = ![t 0, t 1] := funext fun i => by fin_cases i <;> rfl
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, t2, Op.tensor_apply,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Eij, Matrix.single_apply]
  rw [Finset.sum_eq_single (s 0)]
  · rw [Finset.sum_eq_single (s 1)]
    · rw [Finset.sum_eq_single (t 0)]
      · rw [Finset.sum_eq_single (t 1)]
        · simp [← hs, ← ht]
        · intro d _ hd; simp [hd]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [hb]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun d _ => by simp [ha]
  · simp

/-! ### Telescoping subspace and operators -/

def telMap : Bond →ₗ[ℂ] Triple where
  toFun K := rightBond K - leftBond K
  map_add' A B := by rw [rightBond_add, leftBond_add]; abel
  map_smul' r A := by rw [rightBond_smul, leftBond_smul, RingHom.id_apply, smul_sub]

def Vtel : Submodule ℂ Triple := LinearMap.range telMap

theorem mem_Vtel_iff (X : Triple) : X ∈ Vtel ↔ ∃ K : Bond, rightBond K - leftBond K = X := Iff.rfl

theorem tel_mem_Vtel (K : Bond) : rightBond K - leftBond K ∈ Vtel := ⟨K, rfl⟩

def dcOp (h : Bond) : Triple := ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆

def Li (h E : Bond) : Triple :=
  ⁅leftBond h, leftBond E⁆ + ⁅leftBond h, rightBond E⁆ + ⁅rightBond h, leftBond E⁆

def Lin (h E : Bond) : Triple := Complex.I • Li h E

def BD (A B E : Bond) : Triple :=
  ⁅leftBond E + rightBond E, ⁅leftBond A, rightBond B⁆⁆ +
    ⁅leftBond A + rightBond A, ⁅leftBond E, rightBond B⁆ + ⁅leftBond B, rightBond E⁆⁆

def Dop (h E : Bond) : Triple := BD h h E

theorem Li_add_left (A B E : Bond) : Li (A + B) E = Li A E + Li B E := by
  simp only [Li, leftBond_add, rightBond_add, lie_add_left]; abel

theorem Li_add_right (h E F : Bond) : Li h (E + F) = Li h E + Li h F := by
  simp only [Li, leftBond_add, rightBond_add, lie_add_right]; abel

theorem Li_sub_right (h E F : Bond) : Li h (E - F) = Li h E - Li h F := by
  simp only [Li, leftBond_sub, rightBond_sub, lie_sub_right]; abel

theorem Li_smul_left (r : ℂ) (h E : Bond) : Li (r • h) E = r • Li h E := by
  simp only [Li, leftBond_smul, rightBond_smul, lie_smul_left, smul_add]

theorem Li_smul_right (r : ℂ) (h E : Bond) : Li h (r • E) = r • Li h E := by
  simp only [Li, leftBond_smul, rightBond_smul, lie_smul_right, smul_add]

theorem Li_one_left (E : Bond) : Li 1 E = 0 := by
  simp only [Li, leftBond_one, rightBond_one, lie_one_left, add_zero]

theorem Li_one_right (h : Bond) : Li h 1 = 0 := by
  simp only [Li, leftBond_one, rightBond_one, lie_one_right, add_zero]

theorem BD_add_fst (A₁ A₂ B E : Bond) : BD (A₁ + A₂) B E = BD A₁ B E + BD A₂ B E := by
  simp only [BD, leftBond_add, rightBond_add, lie_add_left, lie_add_right]; abel

theorem BD_add_snd (A B₁ B₂ E : Bond) : BD A (B₁ + B₂) E = BD A B₁ E + BD A B₂ E := by
  simp only [BD, leftBond_add, rightBond_add, lie_add_left, lie_add_right]; abel

theorem BD_add_thd (A B E₁ E₂ : Bond) : BD A B (E₁ + E₂) = BD A B E₁ + BD A B E₂ := by
  simp only [BD, leftBond_add, rightBond_add, lie_add_left, lie_add_right]; abel

theorem BD_smul_fst (r : ℂ) (A B E : Bond) : BD (r • A) B E = r • BD A B E := by
  simp only [BD, leftBond_smul, rightBond_smul, lie_add_left, lie_add_right, lie_smul_left,
    lie_smul_right, smul_add]

theorem BD_smul_snd (r : ℂ) (A B E : Bond) : BD A (r • B) E = r • BD A B E := by
  simp only [BD, leftBond_smul, rightBond_smul, lie_add_left, lie_add_right, lie_smul_left,
    lie_smul_right, smul_add]

theorem BD_smul_thd (r : ℂ) (A B E : Bond) : BD A B (r • E) = r • BD A B E := by
  simp only [BD, leftBond_smul, rightBond_smul, lie_add_left, lie_add_right, lie_smul_left,
    lie_smul_right, smul_add]

theorem BD_one_fst (B E : Bond) : BD 1 B E = 0 := by
  simp only [BD, leftBond_one, rightBond_one, lie_one_left, lie_zero_right, zero_add]
  rw [lie_add_left, lie_one_left, add_zero]

theorem BD_one_snd (A E : Bond) : BD A 1 E = 0 := by
  simp only [BD, leftBond_one, rightBond_one, lie_one_left, lie_one_right, add_zero, lie_zero_right]

theorem Dop_add_right (h E₁ E₂ : Bond) : Dop h (E₁ + E₂) = Dop h E₁ + Dop h E₂ :=
  BD_add_thd h h E₁ E₂

theorem Dop_smul_right (r : ℂ) (h E : Bond) : Dop h (r • E) = r • Dop h E :=
  BD_smul_thd r h h E

theorem Dop_one_right (h : Bond) : Dop h 1 = 0 := by
  simp only [Dop, BD, leftBond_one, rightBond_one, lie_add_left, lie_one_left, lie_one_right,
    add_zero, lie_zero_right]

theorem Dop_self (h : Bond) : Dop h h = (3 : ℂ) • dcOp h := by
  simp only [Dop, BD, dcOp]
  have h1 : ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆ + ⁅leftBond h, rightBond h⁆⁆ =
      ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ +
      ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ := lie_add_right _ _ _
  rw [h1]
  module

theorem dcOp_add_scalar (h : Bond) (s : ℂ) : dcOp (h + s • 1) = dcOp h := by
  simp only [dcOp, leftBond_add, rightBond_add, leftBond_smul, rightBond_smul, leftBond_one,
    rightBond_one, lie_add_left, lie_add_right, lie_smul_left, lie_smul_right, lie_one_left,
    lie_one_right, smul_zero, add_zero]

theorem Li_add_scalar (h E : Bond) (s : ℂ) : Li (h + s • 1) E = Li h E := by
  rw [Li_add_left, Li_smul_left, Li_one_left, smul_zero, add_zero]

theorem Dop_add_scalar (h E : Bond) (s : ℂ) : Dop (h + s • 1) E = Dop h E := by
  simp only [Dop, BD_add_fst, BD_add_snd, BD_smul_fst, BD_smul_snd, BD_one_fst, BD_one_snd,
    smul_zero, add_zero]

/-! ### Canonical building blocks -/

def hZ (Z : Site) : Bond := t2 Z Z
def hV (V : Site) : Bond := (1 / 2 : ℂ) • (t2 V 1 + t2 1 V)
def hGauge (G : Site) : Bond := t2 G 1 - t2 1 G
def hSym (c : ℂ) (Z V : Site) : Bond := c • hZ Z + hV V
def hFull (c : ℂ) (Z V G : Site) : Bond := hSym c Z V + hGauge G

def Es (Z V : Site) : Bond := (1 / 2 : ℂ) • (t2 Z ⁅Z, V⁆ - t2 ⁅Z, V⁆ Z)
def E1Z (Z G : Site) : Bond := t2 Z ⁅Z, G⁆ + t2 ⁅Z, G⁆ Z
def E1V (V G : Site) : Bond := t2 ⁅V, G⁆ 1
def Esymr (c : ℂ) (Z V : Site) : Bond := c • Es Z V
def E0r (c : ℂ) (Z V G : Site) : Bond := Esymr c Z V + c • E1Z Z G + E1V V G

/-! ### Lemma 1: Gauge invariance of `Li` -/

theorem Li_gauge (G : Site) (X : Bond) :
    Li (hGauge G) X = -(rightBond ⁅t2 G 1, X⁆ - leftBond ⁅t2 G 1, X⁆) := by
  have hshift : leftBond (hGauge G) = t3 G 1 1 - t3 1 G 1 := by
    simp only [hGauge, leftBond_sub, leftBond_t2]
  have hrshift : rightBond (hGauge G) = t3 1 G 1 - t3 1 1 G := by
    simp only [hGauge, rightBond_sub, rightBond_t2]
  have hcomm_r : ⁅t3 G 1 1, rightBond X⁆ = 0 := by
    rw [bond_eq_sum_Eij X]
    simp only [rightBond_sum, rightBond_smul, rightBond_t2, lie_sum_right, lie_smul_right,
      lie_t3_left_right, lie_one_left, t3_zero_mid, smul_zero, Finset.sum_const_zero]
  have hcomm_l : ⁅t3 1 1 G, leftBond X⁆ = 0 := by
    rw [bond_eq_sum_Eij X]
    simp only [leftBond_sum, leftBond_smul, leftBond_t2, lie_sum_right, lie_smul_right,
      lie_t3_right_left, lie_one_left, t3_zero_mid, smul_zero, Finset.sum_const_zero]
  rw [Li, hshift, hrshift, lie_sub_left, lie_sub_left, lie_sub_left, hcomm_r, hcomm_l,
    rightBond_lie, leftBond_lie, rightBond_t2, leftBond_t2]
  abel

theorem Li_gauge_mem_Vtel (G : Site) (X : Bond) : Li (hGauge G) X ∈ Vtel := by
  rw [Li_gauge]
  exact Vtel.neg_mem (tel_mem_Vtel _)

/-! ### Lemma 2: Particular solution `E0r` of `dcOp - Li = tel K0` -/

theorem dcOp_sub_Li_E0r_mem_Vtel (c : ℂ) (Z V G : Site) :
    dcOp (hFull c Z V G) - Li (hFull c Z V G) (E0r c Z V G) ∈ Vtel := by
  let U : Site := (1 / 2 : ℂ) • V + G
  let W : Site := (1 / 2 : ℂ) • V - G
  let h0 : Bond := hFull c Z V G
  have hh0 : h0 = c • t2 Z Z + t2 U 1 + t2 1 W := by
    simp only [h0, hFull, hSym, hZ, hV, hGauge, U, W, t2_add_left, t2_sub_right, t2_smul_left,
      t2_smul_right, smul_add]
    abel
  let A : Bond := c • t2 Z ⁅Z, U⁆
  let B : Bond := -(c • t2 ⁅Z, W⁆ Z) + t2 ⁅W, U⁆ 1
  have hE : E0r c Z V G = A + B := by
    have hZU : ⁅Z, U⁆ = (1 / 2 : ℂ) • ⁅Z, V⁆ + ⁅Z, G⁆ := by
      simp only [U, lie_add_right, lie_smul_right]
    have hZW : ⁅Z, W⁆ = (1 / 2 : ℂ) • ⁅Z, V⁆ - ⁅Z, G⁆ := by
      simp only [W, lie_sub_right, lie_smul_right]
    have hWU : ⁅W, U⁆ = ⁅V, G⁆ := by
      simp only [U, W, lie_add_right, lie_sub_left, lie_smul_left, lie_smul_right, lie_self_zero]
      have hGV : ⁅G, V⁆ = -⁅V, G⁆ := by simp only [Ring.lie_def, neg_sub]
      rw [hGV]; module
    simp only [E0r, Esymr, Es, E1Z, E1V, A, B, hZU, hZW, hWU, t2_add_right, t2_sub_left,
      t2_smul_left, t2_smul_right, smul_add, smul_sub, smul_smul]
    module
  have h12_23 : ⁅leftBond h0, rightBond h0⁆ = leftBond A + rightBond B := by
    rw [hh0]
    simp only [leftBond_add, rightBond_add, leftBond_smul, rightBond_smul, leftBond_t2, rightBond_t2,
      lie_add_left, lie_add_right, lie_smul_left, lie_smul_right, lie_t3_left_right,
      lie_self_zero, t3_zero_mid, lie_one_left, lie_one_right, smul_zero, add_zero, zero_add,
      A, B, rightBond_neg]
    have hWZ : ⁅W, Z⁆ = -⁅Z, W⁆ := by simp only [Ring.lie_def, neg_sub]
    rw [hWZ, t3_neg_mid, smul_neg]
    abel
  have h12_A23 : ⁅leftBond h0, rightBond A⁆ = -(c • t3 1 ⁅Z, W⁆ ⁅Z, U⁆) := by
    rw [hh0]
    simp only [A, leftBond_add, leftBond_smul, rightBond_smul, leftBond_t2, rightBond_t2,
      lie_add_left, lie_smul_left, lie_smul_right, lie_t3_left_right, lie_self_zero, lie_one_left,
      t3_zero_mid, smul_zero, zero_add]
    have hWZ : ⁅W, Z⁆ = -⁅Z, W⁆ := by simp only [Ring.lie_def, neg_sub]
    rw [hWZ, t3_neg_mid, smul_neg]
  have h23_B12 : ⁅rightBond h0, leftBond B⁆ = c • t3 ⁅Z, W⁆ ⁅Z, U⁆ 1 := by
    rw [hh0]
    simp only [B, rightBond_add, rightBond_smul, leftBond_add, leftBond_neg, leftBond_smul,
      rightBond_t2, leftBond_t2, lie_add_left, lie_add_right, lie_neg_right, lie_smul_left,
      lie_smul_right, lie_t3_right_left, lie_self_zero, lie_one_left, lie_one_right,
      t3_zero_mid, smul_zero, add_zero, zero_add]
    have hUZ : ⁅U, Z⁆ = -⁅Z, U⁆ := by simp only [Ring.lie_def, neg_sub]
    rw [hUZ, t3_neg_mid, smul_neg, neg_neg]
  let C : Bond := c • t2 ⁅Z, W⁆ ⁅Z, U⁆
  refine ⟨⁅h0, B⁆ + C, ?_⟩
  change rightBond (⁅h0, B⁆ + C) - leftBond (⁅h0, B⁆ + C) = dcOp h0 - Li h0 (E0r c Z V G)
  rw [rightBond_add, leftBond_add, rightBond_lie, leftBond_lie,
    dcOp, h12_23, Li, hE,
    leftBond_add A B, rightBond_add A B,
    lie_add_left, lie_add_right, lie_add_right, lie_add_right, lie_add_right, lie_add_right,
    h12_A23, h23_B12]
  simp only [C, rightBond_smul, leftBond_smul, rightBond_t2, leftBond_t2]
  abel

/-! ### Fast pre-simplified inner commutators and `t3` normalizer -/

private theorem lie_hZ_hZ (Z : Site) : ⁅leftBond (hZ Z), rightBond (hZ Z)⁆ = 0 := by
  simp only [hZ, leftBond_t2, rightBond_t2, lie_t3_left_right, lie_self_zero, t3_zero_mid]

private theorem lie_hV_hV (V : Site) : ⁅leftBond (hV V), rightBond (hV V)⁆ = 0 := by
  simp only [hV, leftBond_smul, rightBond_smul, leftBond_add, rightBond_add, leftBond_t2,
    rightBond_t2, lie_smul_left, lie_smul_right, lie_add_left, lie_add_right, lie_t3_left_right,
    lie_self_zero, lie_one_left, lie_one_right, t3_zero_mid, add_zero, smul_zero]

private theorem lie_hG_hG (G : Site) : ⁅leftBond (hGauge G), rightBond (hGauge G)⁆ = 0 := by
  simp only [hGauge, leftBond_sub, rightBond_sub, leftBond_t2, rightBond_t2, lie_sub_left,
    lie_sub_right, lie_t3_left_right, lie_self_zero, lie_one_left, lie_one_right, t3_zero_mid,
    sub_self]

private theorem lie_hZ_hV (Z V : Site) :
    ⁅leftBond (hZ Z), rightBond (hV V)⁆ = (1 / 2 : ℂ) • t3 Z ⁅Z, V⁆ 1 := by
  simp only [hZ, hV, rightBond_smul, leftBond_t2, rightBond_add, rightBond_t2, lie_smul_right,
    lie_add_right, lie_t3_left_right, lie_one_right, t3_zero_mid, add_zero]

private theorem lie_hV_hZ (Z V : Site) :
    ⁅leftBond (hV V), rightBond (hZ Z)⁆ = (-(1 / 2 : ℂ)) • t3 1 ⁅Z, V⁆ Z := by
  simp only [hZ, hV, leftBond_smul, leftBond_add, leftBond_t2, rightBond_t2, lie_smul_left,
    lie_add_left, lie_t3_left_right, lie_one_left, t3_zero_mid, zero_add]
  have hVZ : ⁅V, Z⁆ = -⁅Z, V⁆ := by simp only [Ring.lie_def, neg_sub]
  rw [hVZ, t3_neg_mid, smul_neg, neg_smul]

private theorem lie_hZ_hG (Z G : Site) :
    ⁅leftBond (hZ Z), rightBond (hGauge G)⁆ = t3 Z ⁅Z, G⁆ 1 := by
  simp only [hZ, hGauge, leftBond_t2, rightBond_sub, rightBond_t2, lie_sub_right,
    lie_t3_left_right, lie_one_right, t3_zero_mid, sub_zero]

private theorem lie_hG_hZ (Z G : Site) :
    ⁅leftBond (hGauge G), rightBond (hZ Z)⁆ = t3 1 ⁅Z, G⁆ Z := by
  simp only [hZ, hGauge, leftBond_sub, leftBond_t2, rightBond_t2, lie_sub_left,
    lie_t3_left_right, lie_one_left, t3_zero_mid, zero_sub]
  have hGZ : ⁅G, Z⁆ = -⁅Z, G⁆ := by simp only [Ring.lie_def, neg_sub]
  rw [hGZ, t3_neg_mid, neg_neg]

private theorem lie_hV_hG (V G : Site) :
    ⁅leftBond (hV V), rightBond (hGauge G)⁆ = (1 / 2 : ℂ) • t3 1 ⁅V, G⁆ 1 := by
  simp only [hV, hGauge, leftBond_smul, leftBond_add, rightBond_sub, leftBond_t2, rightBond_t2,
    lie_smul_left, lie_add_left, lie_sub_right, lie_t3_left_right, lie_one_left, lie_one_right,
    t3_zero_mid, smul_zero, zero_add, sub_zero]

private theorem lie_hG_hV (V G : Site) :
    ⁅leftBond (hGauge G), rightBond (hV V)⁆ = (1 / 2 : ℂ) • t3 1 ⁅V, G⁆ 1 := by
  simp only [hV, hGauge, rightBond_smul, rightBond_add, leftBond_sub, leftBond_t2, rightBond_t2,
    lie_smul_right, lie_add_right, lie_sub_left, lie_t3_left_right, lie_one_left, lie_one_right,
    t3_zero_mid, zero_sub]
  have hGV : ⁅G, V⁆ = -⁅V, G⁆ := by simp only [Ring.lie_def, neg_sub]
  rw [hGV, t3_neg_mid, neg_neg, neg_zero, add_zero]

local macro "t3_norm" : tactic => `(tactic| (
  simp only [BD, Li,
    lie_hZ_hZ, lie_hV_hV, lie_hG_hG, lie_hZ_hV, lie_hV_hZ, lie_hZ_hG, lie_hG_hZ,
    lie_hV_hG, lie_hG_hV, lie_zero_left, lie_zero_right, zero_add, add_zero]
  simp only [hZ, hV, hGauge, Es, E1Z, E1V,
    leftBond_add, rightBond_add, leftBond_sub, rightBond_sub, leftBond_neg, rightBond_neg,
    leftBond_smul, rightBond_smul, leftBond_t2, rightBond_t2,
    lie_add_left, lie_add_right, lie_sub_left, lie_sub_right, lie_neg_left, lie_neg_right,
    lie_smul_left, lie_smul_right, lie_t3_left_right, lie_t3_right_left,
    lie_self_zero, lie_one_left, lie_one_right, lie_zero_left, lie_zero_right,
    t3_zero_mid, smul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  simp only [
    Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul,
    t3_mul, t3_add_left, t3_add_mid, t3_add_right,
    t3_sub_left, t3_sub_mid, t3_sub_right,
    t3_neg_left, t3_neg_mid, t3_neg_right,
    t3_smul_left, t3_smul_mid, t3_smul_right,
    t3_zero_left, t3_zero_mid, t3_zero_right,
    mul_one, one_mul, mul_zero, zero_mul, mul_assoc,
    add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  module))

/-! ### Lemma 4: Exact gauge elimination `D(hFull, E0r) - D(hSym, Esymr) - Li(hSym, FG) ∈ Vtel` -/

def FG1 (c : ℂ) (Z V G : Site) : Bond :=
  let ZV := ⁅Z, V⁆; let ZG := ⁅Z, G⁆; let VG := ⁅V, G⁆
  c • ((-(3 / 2 : ℂ)) • t2 Z ⁅G, ZV⁆ + (1 / 2 : ℂ) • t2 ⁅G, ZV⁆ Z +
       (1 / 2 : ℂ) • t2 Z ⁅V, ZG⁆ + (1 / 2 : ℂ) • t2 ⁅V, ZG⁆ Z -
       t2 ZV ZG + t2 ZG ZV) +
  (1 / 4 : ℂ) • (t2 ⁅V, VG⁆ 1 + t2 1 ⁅V, VG⁆)

def FG2 (c : ℂ) (Z V G : Site) : Bond :=
  let ZG := ⁅Z, G⁆; let VG := ⁅V, G⁆
  c • (-(t2 Z ⁅G, ZG⁆) - t2 ⁅G, ZG⁆ Z + (2 : ℂ) • t2 ZG ZG) -
  (1 / 2 : ℂ) • (t2 ⁅G, VG⁆ 1 + t2 1 ⁅G, VG⁆)

private theorem d3_c0 (V G : Site) : BD (hGauge G) (hGauge G) (E1V V G) = 0 := by t3_norm

private theorem d3_c1 (Z G : Site) :
    let ZG := ⁅Z, G⁆
    let K3 : Bond := -(t2 ⁅G, ZG⁆ ZG + t2 ZG ⁅G, ZG⁆)
    BD (hGauge G) (hGauge G) (E1Z Z G) = rightBond K3 - leftBond K3 := by
  intro ZG K3; dsimp only [ZG, K3]; t3_norm

private theorem d2_c0 (V G : Site) :
    let VG := ⁅V, G⁆
    let FG20 : Bond := (-(1 / 2 : ℂ)) • (t2 ⁅G, VG⁆ 1 + t2 1 ⁅G, VG⁆)
    let K20 : Bond := (-(1 / 4 : ℂ)) • t2 ⁅V, ⁅G, VG⁆⁆ 1
    BD (hV V) (hGauge G) (E1V V G) + BD (hGauge G) (hV V) (E1V V G) - Li (hV V) FG20 =
      rightBond K20 - leftBond K20 := by
  intro VG FG20 K20; dsimp only [VG, FG20, K20]; t3_norm

private theorem d2_c2 (Z G : Site) :
    let ZG := ⁅Z, G⁆; let ZZG := ⁅Z, ZG⁆; let Z2 := Z * Z
    let FG21 : Bond := -(t2 Z ⁅G, ZG⁆) - t2 ⁅G, ZG⁆ Z + (2 : ℂ) • t2 ZG ZG
    let K22 : Bond := t2 ZZG ⁅Z2, G⁆ - t2 ⁅G, ZZG⁆ Z2
    BD (hZ Z) (hGauge G) (E1Z Z G) + BD (hGauge G) (hZ Z) (E1Z Z G) - Li (hZ Z) FG21 =
      rightBond K22 - leftBond K22 := by
  intro ZG ZZG Z2 FG21 K22; dsimp only [ZG, ZZG, Z2, FG21, K22]; t3_norm

private theorem d2_c1 (Z V G : Site) :
    let ZV := ⁅Z, V⁆; let ZG := ⁅Z, G⁆; let VG := ⁅V, G⁆
    let GZG := ⁅G, ZG⁆; let GZV := ⁅G, ZV⁆; let VZG := ⁅V, ZG⁆
    let FG21 : Bond := -(t2 Z GZG) - t2 GZG Z + (2 : ℂ) • t2 ZG ZG
    let FG20 : Bond := (-(1 / 2 : ℂ)) • (t2 ⁅G, VG⁆ 1 + t2 1 ⁅G, VG⁆)
    let K21 : Bond :=
      (1 / 2 : ℂ) • t2 GZG ZV - (1 / 2 : ℂ) • t2 GZV ZG + (3 / 2 : ℂ) • t2 VZG ZG -
      (1 / 2 : ℂ) • t2 ZG GZV + (1 / 2 : ℂ) • t2 ZG VZG + (1 / 2 : ℂ) • t2 ⁅G, GZV⁆ Z -
      t2 ⁅G, VZG⁆ Z
    BD (hZ Z) (hGauge G) (E1V V G) + BD (hGauge G) (hZ Z) (E1V V G) +
      BD (hV V) (hGauge G) (E1Z Z G) + BD (hGauge G) (hV V) (E1Z Z G) +
      BD (hGauge G) (hGauge G) (Es Z V) - Li (hZ Z) FG20 - Li (hV V) FG21 =
      rightBond K21 - leftBond K21 := by
  intro ZV ZG VG GZG GZV VZG FG21 FG20 K21
  dsimp only [ZV, ZG, VG, GZG, GZV, VZG, FG21, FG20, K21]
  t3_norm

private theorem d1_c3 (Z G : Site) : BD (hZ Z) (hZ Z) (E1Z Z G) = 0 := by t3_norm

private theorem d1_c0 (V G : Site) :
    let VG := ⁅V, G⁆
    let FG10 : Bond := (1 / 4 : ℂ) • (t2 ⁅V, VG⁆ 1 + t2 1 ⁅V, VG⁆)
    let K10 : Bond := (1 / 8 : ℂ) • t2 ⁅V, ⁅V, VG⁆⁆ 1
    BD (hV V) (hV V) (E1V V G) - Li (hV V) FG10 = rightBond K10 - leftBond K10 := by
  intro VG FG10 K10; dsimp only [VG, FG10, K10]; t3_norm

private theorem d1_c2 (Z V G : Site) :
    let ZV := ⁅Z, V⁆; let ZG := ⁅Z, G⁆; let ZZV := ⁅Z, ZV⁆; let ZZG := ⁅Z, ZG⁆; let Z2 := Z * Z
    let FG11 : Bond :=
      (-(3 / 2 : ℂ)) • t2 Z ⁅G, ZV⁆ + (1 / 2 : ℂ) • t2 ⁅G, ZV⁆ Z +
      (1 / 2 : ℂ) • t2 Z ⁅V, ZG⁆ + (1 / 2 : ℂ) • t2 ⁅V, ZG⁆ Z -
      t2 ZV ZG + t2 ZG ZV
    let K12 : Bond :=
      (1 / 2 : ℂ) • t2 ZZG ⁅Z2, V⁆ - (1 / 2 : ℂ) • t2 ZZV ⁅Z2, G⁆ +
      (1 / 2 : ℂ) • t2 ⁅G, ZZV⁆ Z2 + (1 / 2 : ℂ) • t2 ⁅V, ZZG⁆ Z2
    BD (hZ Z) (hZ Z) (E1V V G) + BD (hZ Z) (hV V) (E1Z Z G) + BD (hV V) (hZ Z) (E1Z Z G) +
      BD (hZ Z) (hGauge G) (Es Z V) + BD (hGauge G) (hZ Z) (Es Z V) - Li (hZ Z) FG11 =
      rightBond K12 - leftBond K12 := by
  intro ZV ZG ZZV ZZG Z2 FG11 K12
  dsimp only [ZV, ZG, ZZV, ZZG, Z2, FG11, K12]
  t3_norm

private theorem d1_c1 (Z V G : Site) :
    let ZV := ⁅Z, V⁆; let ZG := ⁅Z, G⁆; let VG := ⁅V, G⁆
    let VZV := ⁅V, ZV⁆; let GZV := ⁅G, ZV⁆; let VZG := ⁅V, ZG⁆
    let FG11 : Bond :=
      (-(3 / 2 : ℂ)) • t2 Z GZV + (1 / 2 : ℂ) • t2 GZV Z +
      (1 / 2 : ℂ) • t2 Z VZG + (1 / 2 : ℂ) • t2 VZG Z -
      t2 ZV ZG + t2 ZG ZV
    let FG10 : Bond := (1 / 4 : ℂ) • (t2 ⁅V, VG⁆ 1 + t2 1 ⁅V, VG⁆)
    let K11 : Bond :=
      (-(3 / 4 : ℂ)) • t2 GZV ZV + (1 / 4 : ℂ) • t2 VZG ZV -
      (1 / 4 : ℂ) • t2 VZV ZG + (1 / 4 : ℂ) • t2 ZG VZV -
      (1 / 2 : ℂ) • t2 ZV GZV + (1 / 4 : ℂ) • t2 ⁅G, VZV⁆ Z -
      (1 / 4 : ℂ) • t2 ⁅V, GZV⁆ Z + (1 / 2 : ℂ) • t2 ⁅V, VZG⁆ Z
    BD (hZ Z) (hV V) (E1V V G) + BD (hV V) (hZ Z) (E1V V G) +
      BD (hV V) (hV V) (E1Z Z G) +
      BD (hV V) (hGauge G) (Es Z V) + BD (hGauge G) (hV V) (Es Z V) -
      Li (hZ Z) FG10 - Li (hV V) FG11 = rightBond K11 - leftBond K11 := by
  intro ZV ZG VG VZV GZV VZG FG11 FG10 K11
  dsimp only [ZV, ZG, VG, VZV, GZV, VZG, FG11, FG10, K11]
  t3_norm

theorem Dop_E0r_sub_Dop_Esymr_mem_Vtel (c : ℂ) (Z V G : Site) :
    Dop (hFull c Z V G) (E0r c Z V G) - Dop (hSym c Z V) (Esymr c Z V) -
      Li (hSym c Z V) (FG1 c Z V G + FG2 c Z V G) ∈ Vtel := by
  let ZV := ⁅Z, V⁆; let ZG := ⁅Z, G⁆; let VG := ⁅V, G⁆
  let FG11 : Bond :=
    (-(3 / 2 : ℂ)) • t2 Z ⁅G, ZV⁆ + (1 / 2 : ℂ) • t2 ⁅G, ZV⁆ Z +
    (1 / 2 : ℂ) • t2 Z ⁅V, ZG⁆ + (1 / 2 : ℂ) • t2 ⁅V, ZG⁆ Z -
    t2 ZV ZG + t2 ZG ZV
  let FG10 : Bond := (1 / 4 : ℂ) • (t2 ⁅V, VG⁆ 1 + t2 1 ⁅V, VG⁆)
  let FG21 : Bond := -(t2 Z ⁅G, ZG⁆) - t2 ⁅G, ZG⁆ Z + (2 : ℂ) • t2 ZG ZG
  let FG20 : Bond := (-(1 / 2 : ℂ)) • (t2 ⁅G, VG⁆ 1 + t2 1 ⁅G, VG⁆)
  have h10 : BD (hV V) (hV V) (E1V V G) - Li (hV V) FG10 ∈ Vtel := ⟨_, (d1_c0 V G).symm⟩
  have h11 : BD (hZ Z) (hV V) (E1V V G) + BD (hV V) (hZ Z) (E1V V G) +
      BD (hV V) (hV V) (E1Z Z G) + BD (hV V) (hGauge G) (Es Z V) +
      BD (hGauge G) (hV V) (Es Z V) - Li (hZ Z) FG10 - Li (hV V) FG11 ∈ Vtel :=
    ⟨_, (d1_c1 Z V G).symm⟩
  have h12 : BD (hZ Z) (hZ Z) (E1V V G) + BD (hZ Z) (hV V) (E1Z Z G) +
      BD (hV V) (hZ Z) (E1Z Z G) + BD (hZ Z) (hGauge G) (Es Z V) +
      BD (hGauge G) (hZ Z) (Es Z V) - Li (hZ Z) FG11 ∈ Vtel :=
    ⟨_, (d1_c2 Z V G).symm⟩
  have h20 : BD (hV V) (hGauge G) (E1V V G) + BD (hGauge G) (hV V) (E1V V G) -
      Li (hV V) FG20 ∈ Vtel :=
    ⟨_, (d2_c0 V G).symm⟩
  have h21 : BD (hZ Z) (hGauge G) (E1V V G) + BD (hGauge G) (hZ Z) (E1V V G) +
      BD (hV V) (hGauge G) (E1Z Z G) + BD (hGauge G) (hV V) (E1Z Z G) +
      BD (hGauge G) (hGauge G) (Es Z V) - Li (hZ Z) FG20 - Li (hV V) FG21 ∈ Vtel :=
    ⟨_, (d2_c1 Z V G).symm⟩
  have h22 : BD (hZ Z) (hGauge G) (E1Z Z G) + BD (hGauge G) (hZ Z) (E1Z Z G) -
      Li (hZ Z) FG21 ∈ Vtel :=
    ⟨_, (d2_c2 Z G).symm⟩
  have h31 : BD (hGauge G) (hGauge G) (E1Z Z G) ∈ Vtel := ⟨_, (d3_c1 Z G).symm⟩
  have hsum :
      (c ^ 2 • (BD (hZ Z) (hZ Z) (E1V V G) + BD (hZ Z) (hV V) (E1Z Z G) +
          BD (hV V) (hZ Z) (E1Z Z G) + BD (hZ Z) (hGauge G) (Es Z V) +
          BD (hGauge G) (hZ Z) (Es Z V) - Li (hZ Z) FG11) +
       c • (BD (hZ Z) (hV V) (E1V V G) + BD (hV V) (hZ Z) (E1V V G) +
          BD (hV V) (hV V) (E1Z Z G) + BD (hV V) (hGauge G) (Es Z V) +
          BD (hGauge G) (hV V) (Es Z V) - Li (hZ Z) FG10 - Li (hV V) FG11) +
       (BD (hV V) (hV V) (E1V V G) - Li (hV V) FG10)) +
      (c ^ 2 • (BD (hZ Z) (hGauge G) (E1Z Z G) + BD (hGauge G) (hZ Z) (E1Z Z G) - Li (hZ Z) FG21) +
       c • (BD (hZ Z) (hGauge G) (E1V V G) + BD (hGauge G) (hZ Z) (E1V V G) +
          BD (hV V) (hGauge G) (E1Z Z G) + BD (hGauge G) (hV V) (E1Z Z G) +
          BD (hGauge G) (hGauge G) (Es Z V) - Li (hZ Z) FG20 - Li (hV V) FG21) +
       (BD (hV V) (hGauge G) (E1V V G) + BD (hGauge G) (hV V) (E1V V G) - Li (hV V) FG20)) +
      c • BD (hGauge G) (hGauge G) (E1Z Z G) ∈ Vtel :=
    Vtel.add_mem (Vtel.add_mem
      (Vtel.add_mem (Vtel.add_mem (Vtel.smul_mem _ h12) (Vtel.smul_mem _ h11)) h10)
      (Vtel.add_mem (Vtel.add_mem (Vtel.smul_mem _ h22) (Vtel.smul_mem _ h21)) h20))
      (Vtel.smul_mem _ h31)
  have hFG1 : FG1 c Z V G = c • FG11 + FG10 := rfl
  have hFG2 : FG2 c Z V G = c • FG21 + FG20 := by
    simp only [FG2, FG21, FG20, ZG, VG, neg_smul, sub_eq_add_neg]
  convert hsum using 1
  rw [hFG1, hFG2]
  simp only [Dop, hFull, hSym, E0r, Esymr,
    BD_add_fst, BD_add_snd, BD_add_thd, BD_smul_fst, BD_smul_snd, BD_smul_thd,
    Li_add_left, Li_add_right, Li_smul_left, Li_smul_right,
    d1_c3, d3_c0, smul_zero, add_zero, zero_add, pow_two]
  module

/-! ### Lemma 5: Reduction of `D(hSym, Esymr) + Li(hSym, F0)` to `leftBond XY (mod Vtel)` -/

def F0 (c : ℂ) (Z V : Site) : Bond :=
  let ZV := ⁅Z, V⁆; let ZZV := ⁅Z, ZV⁆; let VZV := ⁅V, ZV⁆; let Z2 := Z * Z
  c ^ 2 • (t2 Z2 ZZV + t2 ZZV Z2) +
  c • ((3 / 4 : ℂ) • (t2 Z VZV + t2 VZV Z) - (1 / 2 : ℂ) • t2 ZV ZV)

def XYoff (c : ℂ) (Z V : Site) : Bond :=
  let ZV := ⁅Z, V⁆; let ZZV := ⁅Z, ZV⁆; let VZV := ⁅V, ZV⁆; let Z2V := ⁅Z * Z, V⁆
  (-(3 / 2 : ℂ) * c) • (t2 ZV VZV + t2 VZV ZV) +
  (-(3 / 2 : ℂ) * c ^ 2) • (t2 ZZV Z2V + t2 Z2V ZZV)

def XYdiag (c : ℂ) (Z V : Site) : Bond :=
  let ZV := ⁅Z, V⁆; let ZZV := ⁅Z, ZV⁆; let VZV := ⁅V, ZV⁆
  let Z2 := Z * Z; let Z3 := Z2 * Z
  ((1 / 2 : ℂ) * c) • (t2 Z ⁅V, VZV⁆ + t2 ⁅V, VZV⁆ Z) +
  ((3 / 2 : ℂ) * c ^ 2) • (t2 Z2 ⁅V, ZZV⁆ + t2 ⁅V, ZZV⁆ Z2) +
  c ^ 3 • (t2 Z3 ⁅Z, ZZV⁆ + t2 ⁅Z, ZZV⁆ Z3)

def XY (c : ℂ) (Z V : Site) : Bond := XYoff c Z V + XYdiag c Z V

private theorem W3_c3 (Z V : Site) :
    let ZV := ⁅Z, V⁆; let ZZV := ⁅Z, ZV⁆; let Z2 := Z * Z; let Z3 := Z2 * Z
    let F02 : Bond := t2 Z2 ZZV + t2 ZZV Z2
    let XY3 : Bond := t2 Z3 ⁅Z, ZZV⁆ + t2 ⁅Z, ZZV⁆ Z3
    BD (hZ Z) (hZ Z) (Es Z V) + Li (hZ Z) F02 = leftBond XY3 := by
  intro ZV ZZV Z2 Z3 F02 XY3
  dsimp only [ZV, ZZV, Z2, Z3, F02, XY3]
  t3_norm

private theorem W3_c2 (Z V : Site) :
    let ZV := ⁅Z, V⁆; let ZZV := ⁅Z, ZV⁆; let VZV := ⁅V, ZV⁆; let Z2 := Z * Z; let Z2V := ⁅Z2, V⁆
    let F02 : Bond := t2 Z2 ZZV + t2 ZZV Z2
    let F01 : Bond := (3 / 4 : ℂ) • (t2 Z VZV + t2 VZV Z) - (1 / 2 : ℂ) • t2 ZV ZV
    let Y2 : Bond :=
      (-(1 / 2 : ℂ)) • t2 Z2V ZZV - (1 / 4 : ℂ) • t2 ZZV Z2V + (1 / 4 : ℂ) • t2 ⁅V, ZZV⁆ Z2
    let XY2 : Bond :=
      (-(3 / 2 : ℂ)) • (t2 ZZV Z2V + t2 Z2V ZZV) + (3 / 2 : ℂ) • (t2 Z2 ⁅V, ZZV⁆ + t2 ⁅V, ZZV⁆ Z2)
    BD (hZ Z) (hV V) (Es Z V) + BD (hV V) (hZ Z) (Es Z V) + Li (hZ Z) F01 + Li (hV V) F02 =
      (rightBond Y2 - leftBond Y2) + leftBond XY2 := by
  intro ZV ZZV VZV Z2 Z2V F02 F01 Y2 XY2
  dsimp only [ZV, ZZV, VZV, Z2, Z2V, F02, F01, Y2, XY2]
  t3_norm

private theorem W3_c1 (Z V : Site) :
    let ZV := ⁅Z, V⁆; let VZV := ⁅V, ZV⁆
    let F01 : Bond := (3 / 4 : ℂ) • (t2 Z VZV + t2 VZV Z) - (1 / 2 : ℂ) • t2 ZV ZV
    let Y1 : Bond :=
      (-(3 / 8 : ℂ)) • t2 VZV ZV - (1 / 2 : ℂ) • t2 ZV VZV + (1 / 8 : ℂ) • t2 ⁅V, VZV⁆ Z
    let XY1 : Bond :=
      (-(3 / 2 : ℂ)) • (t2 ZV VZV + t2 VZV ZV) + (1 / 2 : ℂ) • (t2 Z ⁅V, VZV⁆ + t2 ⁅V, VZV⁆ Z)
    BD (hV V) (hV V) (Es Z V) + Li (hV V) F01 =
      (rightBond Y1 - leftBond Y1) + leftBond XY1 := by
  intro ZV VZV F01 Y1 XY1
  dsimp only [ZV, VZV, F01, Y1, XY1]
  t3_norm

theorem W3_sub_leftBond_XY_mem_Vtel (c : ℂ) (Z V : Site) :
    Dop (hSym c Z V) (Esymr c Z V) + Li (hSym c Z V) (F0 c Z V) - leftBond (XY c Z V) ∈ Vtel := by
  let ZV := ⁅Z, V⁆; let ZZV := ⁅Z, ZV⁆; let VZV := ⁅V, ZV⁆
  let Z2 := Z * Z; let Z3 := Z2 * Z; let Z2V := ⁅Z2, V⁆
  let F02 : Bond := t2 Z2 ZZV + t2 ZZV Z2
  let F01 : Bond := (3 / 4 : ℂ) • (t2 Z VZV + t2 VZV Z) - (1 / 2 : ℂ) • t2 ZV ZV
  let XY3 : Bond := t2 Z3 ⁅Z, ZZV⁆ + t2 ⁅Z, ZZV⁆ Z3
  let XY2 : Bond :=
    (-(3 / 2 : ℂ)) • (t2 ZZV Z2V + t2 Z2V ZZV) + (3 / 2 : ℂ) • (t2 Z2 ⁅V, ZZV⁆ + t2 ⁅V, ZZV⁆ Z2)
  let XY1 : Bond :=
    (-(3 / 2 : ℂ)) • (t2 ZV VZV + t2 VZV ZV) + (1 / 2 : ℂ) • (t2 Z ⁅V, VZV⁆ + t2 ⁅V, VZV⁆ Z)
  have h1 : BD (hV V) (hV V) (Es Z V) + Li (hV V) F01 - leftBond XY1 ∈ Vtel := by
    rw [W3_c1 Z V, add_sub_cancel_right]; exact tel_mem_Vtel _
  have h2 : BD (hZ Z) (hV V) (Es Z V) + BD (hV V) (hZ Z) (Es Z V) +
      Li (hZ Z) F01 + Li (hV V) F02 - leftBond XY2 ∈ Vtel := by
    rw [W3_c2 Z V, add_sub_cancel_right]; exact tel_mem_Vtel _
  have h3 : BD (hZ Z) (hZ Z) (Es Z V) + Li (hZ Z) F02 - leftBond XY3 = 0 :=
    sub_eq_zero.mpr (W3_c3 Z V)
  have hsum : c ^ 2 • (BD (hZ Z) (hV V) (Es Z V) + BD (hV V) (hZ Z) (Es Z V) +
      Li (hZ Z) F01 + Li (hV V) F02 - leftBond XY2) +
      c • (BD (hV V) (hV V) (Es Z V) + Li (hV V) F01 - leftBond XY1) +
      c ^ 3 • (BD (hZ Z) (hZ Z) (Es Z V) + Li (hZ Z) F02 - leftBond XY3) ∈ Vtel := by
    rw [h3, smul_zero, add_zero]
    exact Vtel.add_mem (Vtel.smul_mem _ h2) (Vtel.smul_mem _ h1)
  have hF0 : F0 c Z V = c ^ 2 • F02 + c • F01 := rfl
  have hXY : XY c Z V = c ^ 3 • XY3 + c ^ 2 • XY2 + c • XY1 := by
    simp only [XY, XYoff, XYdiag, XY3, XY2, XY1, ZV, ZZV, VZV, Z2, Z3, Z2V,
      smul_add, smul_smul]
    module
  convert hsum using 1
  rw [hF0, hXY]
  simp only [Dop, hSym, Esymr,
    BD_add_fst, BD_add_snd, BD_smul_fst, BD_smul_snd, BD_smul_thd,
    Li_add_left, Li_add_right, Li_smul_left, Li_smul_right,
    leftBond_add, leftBond_smul, smul_add, smul_sub, smul_smul, pow_succ]
  module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition
