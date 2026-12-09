module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Strings
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.InteractionRange
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! The conserved quantities of the transverse-field Ising ring in fixed axes.

With the exchange along Z and the field along X, the charge of order `n` is

`Q_n = ∑_j (Z_j X_{j+1} ⋯ X_{j+n-1} Y_{j+n} - Y_j X_{j+1} ⋯ X_{j+n-1} Z_{j+n})`.

At a site clear of the cut its density is `i (c_{2s} c_{2s+2n} + c_{2s+1} c_{2s+2n+1})` in the
Majorana operators `c`, and the energy density is
`-i (J c_{2s+1} c_{2s+2} + g c_{2s} c_{2s+1})`. The commutators of the sums over the ring
reduce by `bracket_orbitSum` to commutators of such products, which `bracket_bil_sum`
evaluates. What remains is a difference of two translates of the same operator. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse

open Chain (offset shift)
open Finset
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

/-! ### Sums over Majorana indices -/

/-- A sum over both Majorana indices of each site is a sum over consecutive indices. -/
theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ d ∈ Ico lo hi, (f (2 * d) + f (2 * d + 1)) = ∑ x ∈ Ico (2 * lo) (2 * hi), f x := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ hi h ih =>
    rw [sum_Ico_succ_top h, ih, show 2 * (hi + 1) = 2 * hi + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), add_assoc]

theorem mem_odds {lo hi x : ℕ} :
    x ∈ (Ico lo hi).image (fun d => 2 * d + 1) ↔ x % 2 = 1 ∧ lo ≤ x / 2 ∧ x / 2 < hi := by
  simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨d, hd, rfl⟩
    omega
  · intro h
    exact ⟨x / 2, by omega, by omega⟩

theorem mem_evens {lo hi x : ℕ} :
    x ∈ (Ico lo hi).image (fun d => 2 * d) ↔ x % 2 = 0 ∧ lo ≤ x / 2 ∧ x / 2 < hi := by
  simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨d, hd, rfl⟩
    omega
  · intro h
    exact ⟨x / 2, by omega, by omega⟩

private theorem I_mul_mul_neg_I (c : ℂ) : Complex.I * c * -Complex.I = c := by
  linear_combination (-c) * Complex.I_mul_I

variable {N : ℕ} [NeZero N]

/-! ### The densities at a site -/

/-- The density of the charge of order `n` at site `s`. -/
def chargeAt (N : ℕ) [NeZero N] (n s : ℕ) : Op (Fin 2) (Fin N) :=
  loc N (ends n .Z .Y) s - loc N (ends n .Y .Z) s

theorem translate_chargeAt {n : ℕ} (h : n + 1 ≤ N) (s d : ℕ) :
    translate d (chargeAt N n s) = chargeAt N n (s + d) := by
  rw [chargeAt, map_sub, translate_loc h, translate_loc h, chargeAt]

theorem chargeAt_eq {n s : ℕ} (hn : 1 ≤ n) (h : s + n < N) :
    chargeAt N n s =
      Complex.I • (bil N (2 * s) (2 * s + 2 * n) + bil N (2 * s + 1) (2 * s + 1 + 2 * n)) := by
  rw [bil_even_even hn h, bil_odd_odd hn h, chargeAt, smul_add, smul_smul, smul_smul,
    Complex.I_mul_I, mul_neg, Complex.I_mul_I, neg_neg, neg_one_smul, one_smul]
  abel

theorem sum_chargeAt {n lo hi : ℕ} (hn : 1 ≤ n) (h : lo ≤ hi) (hN : hi + n ≤ N) :
    ∑ d ∈ Ico lo hi, chargeAt N n d =
      Complex.I • ∑ x ∈ Ico (2 * lo) (2 * hi), bil N x (x + 2 * n) := by
  rw [← sum_pairs (fun x => bil N x (x + 2 * n)) h, smul_sum]
  exact sum_congr rfl fun d hd => by
    rw [chargeAt_eq hn (by have := mem_Ico.mp hd; omega), smul_add]

/-- The energy density at site `s` with exchange coefficient `J` and field coefficient `g`. -/
def energyAt (N : ℕ) [NeZero N] (J g : ℂ) (s : ℕ) : Op (Fin 2) (Fin N) :=
  J • loc N (ends 1 .Z .Z) s + g • loc N (fun _ : Fin 1 => Pauli.X) s

theorem translate_energyAt (hN : 2 ≤ N) (J g : ℂ) (s d : ℕ) :
    translate d (energyAt N J g s) = energyAt N J g (s + d) := by
  rw [energyAt, map_add, map_smul, map_smul, translate_loc hN, translate_loc (by omega),
    energyAt]

theorem energyAt_eq {s : ℕ} (h : s + 1 < N) (J g : ℂ) :
    energyAt N J g s =
      Complex.I • (J • bil N (2 * s + 1) (2 * s + 1 + 1) + g • bil N (2 * s) (2 * s + 1)) := by
  rw [bil_odd_even h, bil_site (by omega), energyAt, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul, I_mul_mul_neg_I, I_mul_mul_neg_I]

theorem sum_energyAt {lo hi : ℕ} (hN : hi < N) (J g : ℂ) :
    ∑ d ∈ Ico lo hi, energyAt N J g d =
      Complex.I • (J • ∑ x ∈ (Ico lo hi).image (fun d => 2 * d + 1), bil N x (x + 1)
        + g • ∑ x ∈ (Ico lo hi).image (fun d => 2 * d), bil N x (x + 1)) := by
  rw [sum_image (fun x _ y _ e => by omega), sum_image (fun x _ y _ e => by omega), smul_sum,
    smul_sum, ← sum_add_distrib, smul_sum]
  exact sum_congr rfl fun d hd => energyAt_eq (by have := mem_Ico.mp hd; omega) J g

/-! ### The charges commute with each other -/

theorem bracket_charge {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hN : n + m + 2 ≤ N) :
    bracket (orbitSum (chargeAt N n 0)) (orbitSum (chargeAt N m 0)) = 0 := by
  have eA : chargeAt N n 0 = Complex.I • (bil N 0 (2 * n) + bil N 1 (1 + 2 * n)) := by
    have e := chargeAt_eq (N := N) (s := 0) hn (by omega)
    simpa only [Nat.mul_zero, Nat.zero_add] using e
  have eC : chargeAt N m 0 = Complex.I • (bil N 0 (2 * m) + bil N 1 (1 + 2 * m)) := by
    have e := chargeAt_eq (N := N) (n := m) (s := 0) (by omega) (by omega)
    simpa only [Nat.mul_zero, Nat.zero_add] using e
  have c₁ : bracket (bil N 0 (2 * n)) (∑ x ∈ Ico 0 (2 * (N - m)), bil N x (x + 2 * m)) =
      (2 : ℂ) • bil N 0 (2 * n + 2 * m) - (2 : ℂ) • bil N (2 * n) (0 + 2 * m) := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => by have := mem_Ico.mp hx; omega)]
    simp only [mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp only [add_zero, sub_zero]
  have c₂ : bracket (bil N 1 (1 + 2 * n)) (∑ x ∈ Ico 0 (2 * (N - m)), bil N x (x + 2 * m)) =
      (2 : ℂ) • bil N 1 (1 + 2 * n + 2 * m) - (2 : ℂ) • bil N (1 + 2 * n) (1 + 2 * m) := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => by have := mem_Ico.mp hx; omega)]
    simp only [mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp only [add_zero, sub_zero]
  have c₃ : bracket (bil N 0 (2 * m)) (∑ x ∈ Ico 2 (2 * (m + 1)), bil N x (x + 2 * n)) =
      (2 : ℂ) • bil N 0 (2 * m + 2 * n) + (2 : ℂ) • bil N (2 * m - 2 * n) 0 := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => by have := mem_Ico.mp hx; omega)]
    simp only [mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp only [sub_zero]
  have c₄ : bracket (bil N 1 (1 + 2 * m)) (∑ x ∈ Ico 2 (2 * (m + 1)), bil N x (x + 2 * n)) =
      (2 : ℂ) • bil N 1 (1 + 2 * m + 2 * n) + (2 : ℂ) • bil N (1 + 2 * m - 2 * n) 1 := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => by have := mem_Ico.mp hx; omega)]
    simp only [mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp only [sub_zero]
  have o₁ : orbitSum (bil N (2 * n) (0 + 2 * m)) = orbitSum (bil N 0 (2 * m - 2 * n)) :=
    orbitSum_bil n (by omega) (by omega) (by omega) (by omega)
  have o₂ : orbitSum (bil N (1 + 2 * n) (1 + 2 * m)) = orbitSum (bil N 1 (1 + 2 * m - 2 * n)) :=
    orbitSum_bil n (by omega) (by omega) (by omega) (by omega)
  have s₁ : bil N (2 * m - 2 * n) 0 = -bil N 0 (2 * m - 2 * n) :=
    bil_swap (by omega) (by omega) (by omega)
  have s₂ : bil N (1 + 2 * m - 2 * n) 1 = -bil N 1 (1 + 2 * m - 2 * n) :=
    bil_swap (by omega) (by omega) (by omega)
  have i₁ : 2 * m + 2 * n = 2 * n + 2 * m := by omega
  have i₂ : 1 + 2 * m + 2 * n = 1 + 2 * n + 2 * m := by omega
  rw [bracket_orbitSum _ _ (q := m + 1) (by omega) (by omega)]
  simp only [translate_chargeAt (by omega : n + 1 ≤ N), translate_chargeAt (by omega : m + 1 ≤ N),
    zero_add]
  rw [← bracket_sum_right, ← bracket_sum_left, show N - (m + 1) + 1 = N - m by omega,
    sum_chargeAt (by omega) (Nat.zero_le _) (by omega),
    sum_chargeAt hn (by omega : 1 ≤ m + 1) (by omega), eA, eC, Nat.mul_zero, Nat.mul_one,
    bracket_skew (Complex.I • ∑ x ∈ Ico 2 (2 * (m + 1)), bil N x (x + 2 * n))]
  simp only [bracket_add_left, bracket_smul_left, bracket_smul_right, c₁, c₂, c₃, c₄, s₁, s₂, i₁,
    i₂, map_add, map_sub, map_smul, map_neg, o₁, o₂]
  module

/-! ### The charges commute with the Hamiltonian -/

theorem bracket_energy_charge {n : ℕ} (hn : 2 ≤ n) (hN : n + 2 ≤ N) (J g : ℂ) :
    bracket (orbitSum (energyAt N J g 0)) (orbitSum (chargeAt N n 0)) = 0 := by
  have eA : energyAt N J g 0 = Complex.I • (J • bil N 1 2 + g • bil N 0 1) := by
    have e := energyAt_eq (N := N) (s := 0) (by omega) J g
    simpa only [Nat.mul_zero, Nat.zero_add] using e
  have eC : chargeAt N n 0 = Complex.I • (bil N 0 (2 * n) + bil N 1 (1 + 2 * n)) := by
    have e := chargeAt_eq (N := N) (n := n) (s := 0) (by omega) (by omega)
    simpa only [Nat.mul_zero, Nat.zero_add] using e
  have d₁ : bracket (bil N 1 2) (∑ x ∈ Ico 0 (2 * (N - n)), bil N x (x + 2 * n)) =
      (2 : ℂ) • bil N 1 (2 + 2 * n) - (2 : ℂ) • bil N 2 (1 + 2 * n) := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => by have := mem_Ico.mp hx; omega)]
    simp only [mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp only [add_zero, sub_zero]
  have d₂ : bracket (bil N 0 1) (∑ x ∈ Ico 0 (2 * (N - n)), bil N x (x + 2 * n)) =
      (2 : ℂ) • bil N 0 (1 + 2 * n) - (2 : ℂ) • bil N 1 (0 + 2 * n) := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => by have := mem_Ico.mp hx; omega)]
    simp only [mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp only [add_zero, sub_zero]
  have bound (x : ℕ) : x % 2 = 1 ∧ 1 ≤ x / 2 ∧ x / 2 < n + 1 → x + 1 < 2 * N := by omega
  have bound' (x : ℕ) : x % 2 = 0 ∧ 1 ≤ x / 2 ∧ x / 2 < n + 1 → x + 1 < 2 * N := by omega
  have f₁ : bracket (bil N 0 (2 * n))
      (∑ x ∈ (Ico 1 (n + 1)).image (fun d => 2 * d + 1), bil N x (x + 1)) =
      (2 : ℂ) • bil N (2 * n - 1) 0 := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => bound x (mem_odds.mp hx))]
    simp only [mem_odds]
    split_ifs <;> first | (exfalso; omega) | simp only [sub_zero, zero_add]
  have f₂ : bracket (bil N 1 (1 + 2 * n))
      (∑ x ∈ (Ico 1 (n + 1)).image (fun d => 2 * d + 1), bil N x (x + 1)) =
      (2 : ℂ) • bil N 1 (1 + 2 * n + 1) := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => bound x (mem_odds.mp hx))]
    simp only [mem_odds]
    split_ifs <;> first | (exfalso; omega) | simp only [add_zero, sub_zero]
  have f₃ : bracket (bil N 0 (2 * n))
      (∑ x ∈ (Ico 1 (n + 1)).image (fun d => 2 * d), bil N x (x + 1)) =
      (2 : ℂ) • bil N 0 (2 * n + 1) := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => bound' x (mem_evens.mp hx))]
    simp only [mem_evens]
    split_ifs <;> first | (exfalso; omega) | simp only [add_zero, sub_zero]
  have f₄ : bracket (bil N 1 (1 + 2 * n))
      (∑ x ∈ (Ico 1 (n + 1)).image (fun d => 2 * d), bil N x (x + 1)) =
      (2 : ℂ) • bil N (1 + 2 * n - 1) 1 := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => bound' x (mem_evens.mp hx))]
    simp only [mem_evens]
    split_ifs <;> first | (exfalso; omega) | simp only [sub_zero, zero_add]
  have o : orbitSum (bil N 2 (1 + 2 * n)) = orbitSum (bil N 0 (2 * n - 1)) :=
    orbitSum_bil 1 (by omega) (by omega) (by omega) (by omega)
  have s₁ : bil N (2 * n - 1) 0 = -bil N 0 (2 * n - 1) :=
    bil_swap (by omega) (by omega) (by omega)
  have s₂ : bil N (1 + 2 * n - 1) 1 = -bil N 1 (0 + 2 * n) := by
    rw [show 1 + 2 * n - 1 = 0 + 2 * n by omega]
    exact bil_swap (by omega) (by omega) (by omega)
  have i₁ : 1 + 2 * n + 1 = 2 + 2 * n := by omega
  have i₂ : 2 * n + 1 = 1 + 2 * n := by omega
  rw [bracket_orbitSum _ _ (q := n + 1) (by omega) (by omega)]
  simp only [translate_chargeAt (by omega : n + 1 ≤ N), translate_energyAt (by omega : 2 ≤ N),
    zero_add]
  rw [← bracket_sum_right, ← bracket_sum_left, show N - (n + 1) + 1 = N - n by omega,
    sum_chargeAt (by omega) (Nat.zero_le _) (by omega), sum_energyAt (by omega) J g, eA, eC,
    Nat.mul_zero,
    bracket_skew (Complex.I • (J • ∑ x ∈ (Ico 1 (n + 1)).image (fun d => 2 * d + 1),
      bil N x (x + 1) + g • ∑ x ∈ (Ico 1 (n + 1)).image (fun d => 2 * d), bil N x (x + 1)))]
  simp only [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_smul_right, d₁, d₂,
    f₁, f₂, f₃, f₄, s₁, s₂, i₁, i₂, map_add, map_sub, map_smul, map_neg, o]
  module

/-! ### The Hamiltonian and the charges as sums over the ring -/

omit [NeZero N] in
theorem bondWord_eq (hN : 2 ≤ N) (j : Fin N) : bondWord j = placed j (ends 1 .Z .Z) := by
  funext i
  by_cases h₀ : i = j
  · have e := placed_at j (ends 1 .Z .Z) hN (0 : Fin 2)
    rw [h₀, bondWord_start hN]
    simpa [ends] using e.symm
  · by_cases h₁ : i = offset j 1
    · have e := placed_at j (ends 1 .Z .Z) hN (1 : Fin 2)
      rw [h₁, bondWord_next hN]
      simpa [ends] using e.symm
    · rw [placed_miss j _ i]
      · simp [bondWord, h₀, h₁]
      · intro d
        fin_cases d
        · simpa using h₀
        · simpa using h₁

theorem fieldWord_eq (j : Fin N) (p : Pauli) : fieldWord j p = placed j (fun _ : Fin 1 => p) := by
  funext i
  by_cases h₀ : i = j
  · have e := placed_at j (fun _ : Fin 1 => p) (Nat.pos_of_neZero N) (0 : Fin 1)
    rw [h₀]
    simpa [fieldWord] using e.symm
  · rw [placed_miss j _ i]
    · simp [fieldWord, h₀]
    · intro d
      fin_cases d
      simpa using h₀

/-- Without a field along the exchange axis, the Hamiltonian is the sum of the translates of
its energy density. -/
theorem axisHamiltonian_eq_orbitSum (hN : 2 ≤ N) (q : AxisParameters) (hq : q.h = 0) :
    axisHamiltonian .periodic q N = orbitSum (energyAt N (-(q.J : ℂ)) (-(q.g : ℂ)) 0) := by
  rw [hamiltonian_eq_sum, orbitSum_apply]
  simp only [translate_energyAt hN, zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun d => energyAt N (-(q.J : ℂ)) (-(q.g : ℂ)) d) N]
  refine sum_congr rfl fun j _ => ?_
  rw [interaction, hq, energyAt, loc_val, loc_val, bondWord_eq hN, fieldWord_eq]
  simp

/-- The density of the charge of order `n`: `Z X ⋯ X Y - Y X ⋯ X Z` on `n + 1` sites. -/
def chargeDensity (n : ℕ) : Op (Fin 2) (Fin (n + 1)) :=
  (ends n .Z .Y).matrix - (ends n .Y .Z).matrix

/-- The charge of order `n` on a ring of `N` sites. -/
def axisCharge (N n : ℕ) (h : n + 1 ≤ N) : Op (Fin 2) (Fin N) :=
  Chain.translationSum .periodic h (chargeDensity n)

theorem axisCharge_eq_orbitSum {n : ℕ} (h : n + 1 ≤ N) :
    axisCharge N n h = orbitSum (chargeAt N n 0) := by
  have split : Chain.translationSum .periodic h (chargeDensity n) =
      Chain.translationSum .periodic h (ends n .Z .Y).matrix
        - Chain.translationSum .periodic h (ends n .Y .Z).matrix := by
    simp only [Chain.translationSum, chargeDensity, Op.embed_sub, sum_sub_distrib]
  rw [axisCharge, split, translationSum_matrix, translationSum_matrix, ← map_sub, chargeAt]

/-- The charges of order at least two are conserved. -/
theorem axisCharge_commute_hamiltonian {n : ℕ} (hn : 2 ≤ n) (hN : n + 2 ≤ N) (h : n + 1 ≤ N)
    (q : AxisParameters) (hq : q.h = 0) :
    Commute (axisHamiltonian .periodic q N) (axisCharge N n h) := by
  rw [commute_iff_bracket, axisHamiltonian_eq_orbitSum (by omega) q hq, axisCharge_eq_orbitSum]
  exact bracket_energy_charge hn hN _ _

/-- The charges commute with each other. -/
theorem axisCharge_commute {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hN : n + m + 2 ≤ N)
    (h : n + 1 ≤ N) (h' : m + 1 ≤ N) : Commute (axisCharge N n h) (axisCharge N m h') := by
  rcases lt_trichotomy n m with lt | rfl | gt
  · rw [commute_iff_bracket, axisCharge_eq_orbitSum, axisCharge_eq_orbitSum]
    exact bracket_charge hn lt hN
  · exact Commute.refl _
  · apply Commute.symm
    rw [commute_iff_bracket, axisCharge_eq_orbitSum, axisCharge_eq_orbitSum]
    exact bracket_charge hm gt (by omega)

/-! ### The exact range of the charges -/

omit [NeZero N] in
/-- The charge of order `n` contains the string `Z X ⋯ X Y` on `n + 1` sites with coefficient
one, so its range is not `n`. -/
theorem axisCharge_not_mem {n : ℕ} (hn : 1 ≤ n) (hN : 2 * n + 1 ≤ N) (h : n + 1 ≤ N) :
    axisCharge N n h ∉ Chain.rangeLE (Fin 2) .periodic N n := by
  intro mem
  let first : Fin N := ⟨0, by omega⟩
  have key (L R : Pauli) (i : Fin N) : placed first (ends n L R) i =
      if i.val = 0 then L else if i.val = n then R else if i.val < n then .X else .I := by
    rw [placed_on_interval first _ (by simp only [first]; omega) i]
    by_cases h₀ : i.val = 0
    · simp [first, ends, h₀]
    · by_cases h₁ : i.val = n
      · simp [first, ends, h₁, show n ≠ 0 by omega]
      · by_cases h₂ : i.val < n
        · simp [first, ends, h₀, h₁, h₂, show i.val < n + 1 by omega]
        · simp [first, h₀, h₁, h₂, show ¬ i.val < n + 1 by omega]
  have start (L R : Pauli) (j : Fin N) : placed j (ends n L R) j = L := by
    simpa [ends] using placed_at j (ends n L R) h (0 : Fin (n + 1))
  have same {j : Fin N} (e : placed first (ends n .Z .Y) = placed j (ends n .Z .Y)) :
      j = first := by
    have at_j := congrFun e j
    rw [start, key] at at_j
    split_ifs at at_j with h₀
    exact Fin.ext h₀
  have other (j : Fin N) : placed first (ends n .Z .Y) ≠ placed j (ends n .Y .Z) := by
    intro e
    have at_j := congrFun e j
    rw [start, key] at at_j
    have hj : j.val = n := by
      by_contra ne
      split_ifs at at_j
    have last : placed j (ends n .Y .Z) (offset j n) = .Z := by
      have e' := placed_at j (ends n .Y .Z) h (Fin.last n)
      simpa [ends, show n ≠ 0 by omega] using e'
    have at_end := congrFun e (offset j n)
    have val : (offset j n).val = n + n := by
      rw [Chain.offset_val, hj, Nat.mod_eq_of_lt (by omega)]
    rw [last, key, val, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)] at at_end
    cases at_end
  have wide : ¬ OpenWithin (ends n .Z .Y) n := by
    intro within
    have lt := within (0 : Fin (n + 1)) (Fin.last n) (by simp [ends])
      (by simp [ends, show n ≠ 0 by omega])
    simp at lt
  have zero := coeff_placed_zero mem first (ends n .Z .Y) (by omega) wide
  have expand : axisCharge N n h = ∑ j : Fin N,
      ((placed j (ends n .Z .Y)).matrix - (placed j (ends n .Y .Z)).matrix) := by
    simp only [axisCharge, chargeDensity, Chain.translationSum, Boundary.starts, Op.embed_sub,
      embed_shift_matrix]
  have value : (placed first (ends n .Z .Y)).coeff (axisCharge N n h) = 1 := by
    rw [expand, PauliWord.coeff_sum, sum_eq_single first]
    · rw [PauliWord.coeff_sub, PauliWord.coeff_matrix, PauliWord.coeff_matrix, ite_eq_left rfl,
        ite_eq_right (other first), sub_zero]
    · intro j _ hj
      rw [PauliWord.coeff_sub, PauliWord.coeff_matrix, PauliWord.coeff_matrix,
        ite_eq_right (fun e => hj (same e)), ite_eq_right (other j), sub_zero]
    · intro none
      exact absurd (mem_univ _) none
  rw [value] at zero
  exact one_ne_zero zero

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
