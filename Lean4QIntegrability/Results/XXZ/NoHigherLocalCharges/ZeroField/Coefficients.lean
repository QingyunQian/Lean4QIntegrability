module

public import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Commutator
import Mathlib.Tactic.NormNum

/-! Pauli coefficients that bound the ranges from below.

A string without identity factors that is placed at the first site of a ring is placed at no
other site, as long as it is shorter than the ring (`placed_start_eq`). Its coefficient in a
sum over all positions of another such string is therefore read off at the first site
(`coeff_sum_placed_self`, `coeff_sum_placed_ne`).

The Hamiltonian contains `X_0 X_1` with coefficient one on every ring of at least three sites,
so it does not have range one. The charge contains `X_0 Z_1 Y_2` with coefficient `-2` on every
ring of at least four sites, and three distinct sites do not fit into two, so it does not have
range two. -/

@[expose] public section

namespace Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField

open Chain (offset shift)

/-! ### Strings placed on the ring -/

/-- A string placed at a site determines its letters. -/
theorem placed_inj {m N : ℕ} (hN : m ≤ N) (j : Fin N) {u v : PauliWord m}
    (e : placed j u = placed j v) : u = v := by
  funext d
  have at_d := congrFun e (offset j d.val)
  rwa [placed_at j u hN d, placed_at j v hN d] at at_d

/-- A string without identity factors that agrees with a string at the first site starts at
the first site, on a ring longer than the string. -/
theorem placed_start_eq {m N : ℕ} (pos : 0 < m) (hN : m < N) {first : Fin N}
    (zero : first.val = 0) (u : PauliWord m) {v : PauliWord m} (full : ∀ d, v d ≠ .I)
    {j : Fin N} (e : placed first u = placed j v) : j = first := by
  -- Every site of the string at `j` is one of the first `m` sites.
  have inside (d : Fin m) : (offset j d.val).val < m := by
    by_contra outside
    have at_d := congrFun e (offset j d.val)
    rw [placed_at j v hN.le d, placed_on_interval first u (by omega),
      dite_eq_right (by omega)] at at_d
    exact full d at_d.symm
  apply Fin.ext
  rw [zero]
  by_contra moved
  by_cases short : j.val < m
  · have last := inside ⟨m - j.val, by omega⟩
    rw [Chain.offset_val, show j.val + (m - j.val) = m by omega, Nat.mod_eq_of_lt hN] at last
    exact lt_irrefl m last
  · have start := inside ⟨0, pos⟩
    rw [Chain.offset_val, Nat.add_zero, Nat.mod_eq_of_lt j.isLt] at start
    exact short start

theorem coeff_sum_placed_self {m N : ℕ} (pos : 0 < m) (hN : m < N) {first : Fin N}
    (zero : first.val = 0) {u : PauliWord m} (full : ∀ d, u d ≠ .I) :
    (placed first u).coeff (∑ j : Fin N, (placed j u).matrix) = 1 := by
  rw [PauliWord.coeff_sum, Finset.sum_eq_single first]
  · rw [PauliWord.coeff_matrix, ite_eq_left rfl]
  · intro j _ hj
    rw [PauliWord.coeff_matrix, ite_eq_right fun e => hj (placed_start_eq pos hN zero u full e)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem coeff_sum_placed_ne {m N : ℕ} (pos : 0 < m) (hN : m < N) {first : Fin N}
    (zero : first.val = 0) {u v : PauliWord m} (full : ∀ d, v d ≠ .I) (ne : u ≠ v) :
    (placed first u).coeff (∑ j : Fin N, (placed j v).matrix) = 0 := by
  rw [PauliWord.coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [PauliWord.coeff_matrix, ite_eq_right]
  intro e
  obtain rfl := placed_start_eq pos hN zero u full e
  exact ne (placed_inj hN.le j e)

/-- Three distinct sites do not fit into an interval of two sites. -/
theorem placed_not_within_two {N : ℕ} (hN : 3 ≤ N) (j : Fin N) {w : PauliWord 3}
    (full : ∀ d, w d ≠ .I) : ¬ (placed j w).Within 2 := by
  have active (d : Fin 3) : placed j w (offset j d.val) ≠ .I := by
    rw [placed_at j w hN d]
    exact full d
  have distinct {a c : ℕ} (ha : a < 3) (hc : c < 3) (e : offset j a = offset j c) : a = c :=
    (offset_injective j (by omega) (by omega)).mp e
  rintro (allId | ⟨start, inside⟩)
  · exact active 0 (allId _)
  · obtain ⟨t₀, lt₀, e₀⟩ := inside _ (active 0)
    obtain ⟨t₁, lt₁, e₁⟩ := inside _ (active 1)
    obtain ⟨t₂, lt₂, e₂⟩ := inside _ (active 2)
    rcases (by omega : t₀ = t₁ ∨ t₀ = t₂ ∨ t₁ = t₂) with rfl | rfl | rfl
    · exact absurd (distinct (by decide) (by decide) (e₀.trans e₁.symm)) (by decide)
    · exact absurd (distinct (by decide) (by decide) (e₀.trans e₂.symm)) (by decide)
    · exact absurd (distinct (by decide) (by decide) (e₁.trans e₂.symm)) (by decide)

/-! ### The two lower bounds -/

/-- The zero-field Hamiltonian on a ring of at least three sites does not have range one. -/
theorem hamiltonian_not_mem_range_one {p : XXZ.Parameters} (hp : XXZ.zeroField p) {N : ℕ}
    (hN : 3 ≤ N) :
    XXZ.hamiltonian .periodic p N ∉ Chain.rangeLE (Fin 2) .periodic N 1 := by
  intro mem
  let first : Fin N := ⟨0, by omega⟩
  have zero := coeff_placed_zero mem first (fun _ : Fin 2 => Pauli.X) (by omega) (by decide)
  have expand : XXZ.hamiltonian .periodic p N =
      ∑ j : Fin N, (placed j (fun _ : Fin 2 => Pauli.X)).matrix
        + ∑ j : Fin N, (placed j (fun _ : Fin 2 => Pauli.Y)).matrix
        + (p.Δ : ℂ) • ∑ j : Fin N, (placed j (fun _ : Fin 2 => Pauli.Z)).matrix := by
    rw [hamiltonian_eq_translationSum hp (by omega)]
    simp only [Chain.translationSum, Boundary.starts, embed_density, Finset.sum_add_distrib,
      Finset.smul_sum]
  rw [expand, PauliWord.coeff_add, PauliWord.coeff_add, PauliWord.coeff_smul,
    coeff_sum_placed_self (by decide) (by omega) rfl (by decide),
    coeff_sum_placed_ne (by decide) (by omega) rfl (by decide) (by decide),
    coeff_sum_placed_ne (by decide) (by omega) rfl (by decide) (by decide)] at zero
  norm_num at zero

/-- The charge of range three on a ring of at least four sites does not have range two. -/
theorem charge_not_mem_range_two {N : ℕ} (hN : 4 ≤ N) (Δ : ℝ) :
    Chain.translationSum .periodic (show 3 ≤ N by omega) (chargeDensity Δ) ∉
      Chain.rangeLE (Fin 2) .periodic N 2 := by
  intro mem
  let first : Fin N := ⟨0, by omega⟩
  have zero := PauliWord.coeff_eq_zero_of_not_within mem (placed first ![Pauli.X, .Z, .Y])
    (placed_not_within_two (by omega) first (by decide))
  rw [translationSum_chargeDensity_eq, PauliWord.coeff_smul, PauliWord.coeff_add,
    PauliWord.coeff_smul, PauliWord.coeff_sub, PauliWord.coeff_sub, PauliWord.coeff_add,
    PauliWord.coeff_sub,
    coeff_sum_placed_self (by decide) (by omega) rfl (by decide),
    coeff_sum_placed_ne (by decide) (by omega) rfl (by decide) (by decide),
    coeff_sum_placed_ne (by decide) (by omega) rfl (by decide) (by decide),
    coeff_sum_placed_ne (by decide) (by omega) rfl (by decide) (by decide),
    coeff_sum_placed_ne (by decide) (by omega) rfl (by decide) (by decide),
    coeff_sum_placed_ne (by decide) (by omega) rfl (by decide) (by decide)] at zero
  norm_num at zero

end Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
