module

public import Lean4QIntegrability.Core.LocalCharge.Classification
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-! # Growth of the dimension of local charges modulo scalars and the Hamiltonian

Once both trivial charges are present, the quotient loses no subsequent
increase in dimension. The argument also applies when the Hamiltonian
is scalar. For a hierarchy, only a finite prefix has to coexist at a
common length threshold. -/

@[expose] public section

namespace Lean4QIntegrability.Locality

open Module

section

variable {E : Type*} [Ring E] [Algebra ℂ E] {F : Locality E} {H : E} {r k l : ℕ}

theorem trivialCharges_le_charges (one : 1 ∈ F.space r) (ham : H ∈ F.space r) :
    trivialCharges H ≤ (F.charges H).space r := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | rfl)
  · exact mem_charges.mpr ⟨one, Commute.one_right _⟩
  exact mem_charges.mpr ⟨ham, Commute.refl _⟩

variable [FiniteDimensional ℂ E]

/-- Above the entire trivial sector, the quotient removes a constant dimension. -/
theorem chargeDimension_add_finrank_trivial (one : 1 ∈ F.space r) (ham : H ∈ F.space r)
    (rk : r ≤ k) :
    F.chargeDimension H k + finrank ℂ (trivialCharges H) = finrank ℂ ((F.charges H).space k) := by
  have le := (trivialCharges_le_charges one ham).trans ((F.charges H).mono rk)
  rw [chargeDimension_eq_finrank_sup, sup_eq_left.mpr le,
    Nat.sub_add_cancel (Submodule.finrank_mono le)]

theorem chargeDimension_lt_iff (one : 1 ∈ F.space r) (ham : H ∈ F.space r)
    (rk : r ≤ k) (kl : k ≤ l) :
    F.chargeDimension H k < F.chargeDimension H l ↔
      (F.charges H).space k < (F.charges H).space l := by
  have left := chargeDimension_add_finrank_trivial one ham rk
  have right := chargeDimension_add_finrank_trivial one ham (rk.trans kl)
  constructor
  · intro lt
    apply lt_of_le_not_ge ((F.charges H).mono kl)
    intro le
    exact lt.not_ge (chargeDimension_le le)
  intro lt
  have := Submodule.finrank_lt_finrank_of_lt lt
  omega

theorem chargeDimension_eq_iff (one : 1 ∈ F.space r) (ham : H ∈ F.space r)
    (rk : r ≤ k) (kl : k ≤ l) :
    F.chargeDimension H l = F.chargeDimension H k ↔
      (F.charges H).space l = (F.charges H).space k := by
  constructor
  · intro eq
    refine le_antisymm ?_ ((F.charges H).mono kl)
    by_contra h
    exact ((chargeDimension_lt_iff one ham rk kl).mpr
      (lt_of_le_not_ge ((F.charges H).mono kl) h)).ne eq.symm
  intro eq
  rw [chargeDimension_eq_finrank_sup, chargeDimension_eq_finrank_sup, eq]

theorem chargeDimension_eq_iff_stable (one : 1 ∈ F.space r) (ham : H ∈ F.space r)
    (rk : r ≤ k) (kl : k ≤ l) :
    F.chargeDimension H l = F.chargeDimension H k ↔
      ∀ Q ∈ F.space l, Commute H Q → Q ∈ F.space k :=
  (chargeDimension_eq_iff one ham rk kl).trans (charges_eq_iff kl)

/-- A jump at a single range above the trivial sector is precisely the
appearance of a conserved operator at that exact range. -/
theorem chargeDimension_lt_iff_exactRange (one : 1 ∈ F.space r) (ham : H ∈ F.space r)
    (rk : r < k) :
    F.chargeDimension H (k - 1) < F.chargeDimension H k ↔
      ∃ Q, F.ExactRange Q k ∧ Commute H Q :=
  (chargeDimension_lt_iff one ham (Nat.le_sub_one_of_lt rk) (Nat.sub_le k 1)).trans
    charges_lt_iff

/-- Between any two tested levels, dimension growth is witnessed by an exact
range strictly above the first level and at most the second. -/
theorem chargeDimension_lt_iff_exists (one : 1 ∈ F.space r) (ham : H ∈ F.space r)
    (rk : r ≤ k) (kl : k ≤ l) :
    F.chargeDimension H k < F.chargeDimension H l ↔
      ∃ a, k < a ∧ a ≤ l ∧ ∃ Q, F.ExactRange Q a ∧ Commute H Q := by
  classical
  constructor
  · intro lt
    obtain ⟨Q, hQ, low⟩ := IsConcreteLE.exists_of_lt ((chargeDimension_lt_iff one ham rk kl).mp lt)
    obtain ⟨localQ, comm⟩ := mem_charges.mp hQ
    have existsQ : ∃ a, Q ∈ F.space a := ⟨l, localQ⟩
    have range : k < Nat.find existsQ := by
      by_contra! le
      exact low (mem_charges.mpr ⟨F.mono le (Nat.find_spec existsQ), comm⟩)
    exact ⟨_, range, Nat.find_min' existsQ localQ, Q,
      exactRange_iff_isLeast.mpr ⟨by omega, Nat.find_spec existsQ,
        fun _ h => Nat.find_min' existsQ h⟩, comm⟩
  rintro ⟨a, ka, al, hex⟩
  exact lt_of_le_of_lt ((F.chargeDimension_mono H) (Nat.le_sub_one_of_lt ka))
    (((chargeDimension_lt_iff_exactRange one ham (rk.trans_lt ka)).mpr hex).trans_le
      (F.chargeDimension_mono H al))

/-- Each distinct witnessed range contributes at least one additional
dimension. There is no independence assumption on the chosen witnesses. -/
theorem chargeDimension_add_card_le (one : 1 ∈ F.space r) (ham : H ∈ F.space r)
    (rk : r ≤ k) (s : Finset ℕ)
    (witness : ∀ a ∈ s, r < a ∧ a ≤ k ∧ ∃ Q, F.ExactRange Q a ∧ Commute H Q) :
    F.chargeDimension H r + s.card ≤ F.chargeDimension H k := by
  induction s using Finset.induction_on_max generalizing k with
  | empty => simpa using F.chargeDimension_mono H rk
  | insert a s top ih =>
    obtain ⟨ra, ak, hex⟩ := witness a (Finset.mem_insert_self _ _)
    have prior := ih (Nat.le_sub_one_of_lt ra) (fun b hb => by
      obtain ⟨rb, _, charge⟩ := witness b (Finset.mem_insert_of_mem hb)
      exact ⟨rb, Nat.le_sub_one_of_lt (top b hb), charge⟩)
    have jump := (chargeDimension_lt_iff_exactRange one ham ra).mpr hex
    have fresh : a ∉ s := fun h => (top a h).false
    rw [Finset.card_insert_of_notMem fresh, ← Nat.add_assoc]
    exact (Nat.succ_le_of_lt (prior.trans_lt jump)).trans (F.chargeDimension_mono H ak)

end

section

variable {sizes : Set ℕ} {E : (L : ℕ) → L ∈ sizes → Type*}
  [∀ L hL, Ring (E L hL)] [∀ L hL, Algebra ℂ (E L hL)] [∀ L hL, FiniteDimensional ℂ (E L hL)]
  (F : ∀ L hL, Locality (E L hL)) (H : ∀ L hL, E L hL) {r k : ℕ}

/-- Simultaneous growth from a finite set of exact ranges, each of which
may have its own threshold. No unboundedness of the allowed sizes is needed. -/
theorem eventual_chargeDimension_add_card_le
    (base : ∃ B : ℕ, ∀ L hL, B ≤ L → 1 ∈ (F L hL).space r ∧ H L hL ∈ (F L hL).space r)
    (rk : r ≤ k) (s : Finset ℕ) (levels : ∀ a ∈ s, r < a ∧ a ≤ k)
    (wit : ∀ a ∈ s, ∃ B : ℕ, ∀ L hL, B ≤ L →
      ∃ Q, (F L hL).ExactRange Q a ∧ Commute (H L hL) Q) :
    ∃ B : ℕ, ∀ L hL, B ≤ L →
      (F L hL).chargeDimension (H L hL) r + s.card ≤ (F L hL).chargeDimension (H L hL) k := by
  obtain ⟨B, hb⟩ := base
  let threshold (a : s) : ℕ := (wit a a.property).choose
  refine ⟨max B (s.attach.sup threshold), ?_⟩
  intro L hL large
  obtain ⟨one, ham⟩ := hb L hL ((le_max_left _ _).trans large)
  refine chargeDimension_add_card_le one ham rk s ?_
  intro a ha
  have le : threshold ⟨a, ha⟩ ≤ s.attach.sup threshold :=
    Finset.le_sup (Finset.mem_attach _ _)
  exact ⟨(levels a ha).1, (levels a ha).2,
    (wit a ha).choose_spec L hL (le.trans ((le_max_right _ _).trans large))⟩

variable (R : ℕ → ℕ)
  (base : ∃ B : ℕ, ∀ L hL, B ≤ L → 1 ∈ (F L hL).space r ∧ H L hL ∈ (F L hL).space r)
  (first : r < R 1) (inc : ∀ a, 1 ≤ a → R a < R (a + 1))
  (wit : ∀ a, 1 ≤ a → ∃ B : ℕ, ∀ L hL, B ≤ L →
    ∃ Q, (F L hL).ExactRange Q (R a) ∧ Commute (H L hL) Q)

include base first inc wit

/-- For each positive index, at the specified range itself, the dimension
eventually exceeds the baseline dimension by at least that index.
The hierarchy starts at 1. Its value at 0 is unrestricted. -/
theorem eventual_chargeDimension_at_of_hierarchy (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : ℕ, ∀ L hL, B ≤ L →
      (F L hL).chargeDimension (H L hL) r + n ≤ (F L hL).chargeDimension (H L hL) (R n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let T := fun i : ℕ => R (i + 1)
  have mono : StrictMono T := strictMono_nat_of_lt_succ fun i => inc (i + 1) (by omega)
  have higher (i : ℕ) : r < T i := first.trans_le (mono.monotone (Nat.zero_le i))
  let s := (Finset.range (m + 1)).image T
  have card : s.card = m.succ := (Finset.card_image_of_injective _ mono.injective).trans
    (Finset.card_range _)
  have levels : ∀ a ∈ s, r < a ∧ a ≤ R m.succ := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨higher i, mono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
  have lower := eventual_chargeDimension_add_card_le F H base (higher m).le s levels (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact wit (i + 1) (by omega))
  rwa [card] at lower

/-- Every finite lower bound is eventually attained at some fixed range. -/
theorem eventual_chargeDimension_of_hierarchy :
    ∀ n : ℕ, ∃ k B : ℕ, ∀ L hL, B ≤ L → n ≤ (F L hL).chargeDimension (H L hL) k := by
  rintro (_ | n)
  · exact ⟨r, 0, fun _ _ _ => Nat.zero_le _⟩
  obtain ⟨B, bound⟩ := eventual_chargeDimension_at_of_hierarchy F H R base first inc wit
    (n + 1) (by omega)
  exact ⟨R (n + 1), B, fun L hL large => (Nat.le_add_left _ _).trans (bound L hL large)⟩

theorem uniformCharge_of_hierarchy : UniformCharge F H := by
  obtain ⟨k, B, bound⟩ := eventual_chargeDimension_of_hierarchy F H R base first inc wit 1
  exact (uniformCharge_iff_dimension F H).mpr ⟨k, B, bound⟩

end
end Lean4QIntegrability.Locality
