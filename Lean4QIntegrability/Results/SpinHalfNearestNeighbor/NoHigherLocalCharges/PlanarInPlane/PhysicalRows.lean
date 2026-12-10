module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Commutator

/-! Pauli coefficient equations on the original periodic chain. The first index of the
exchange matrix is the letter at the start of the directed bond. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis hamiltonian)
open XYZZeroField (bondDensity_eq couplings translationSum_exchange)
open XXZAxialField (site_eq_placed)

/-- Pauli coefficient of a periodic Hamiltonian commutator, including the closing bond. -/
theorem commutator_row {N : ℕ} (hN : 2 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (w : PauliWord N) :
    w.coeff ⁅hamiltonian .periodic p N, Q⁆ =
    (∑ a, ∑ b, (p.J a b : ℂ) * ∑ j : Fin N, w.response (placed j ![axis a, axis b]) Q) +
      (∑ a, (p.b a : ℂ) * ∑ j : Fin N, w.response (placed j ![axis a]) Q) := by
  simp only [Ring.lie_def, hamiltonian, dite_eq_left hN, bondDensity_eq, translationSum_exchange,
    couplings, Matrix.map_apply, site_eq_placed, add_mul, mul_add, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, PauliWord.coeff_sub, PauliWord.coeff_sum,
    PauliWord.coeff_add, PauliWord.coeff_smul]
  simp only [← PauliWord.response_eq, PauliWord.coeff_sub, Finset.sum_sub_distrib,
    mul_sub, sub_add_sub_comm]

/-- The coefficient of any test word in the exact conservation equation, including the
closing bond. The charge need not be invariant under lattice translations. -/
theorem conservation_row {N : ℕ} (hN : 2 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .periodic p N) Q) (w : PauliWord N) :
    (∑ a, ∑ b, (p.J a b : ℂ) * ∑ j : Fin N, w.response (placed j ![axis a, axis b]) Q) +
      (∑ a, (p.b a : ℂ) * ∑ j : Fin N, w.response (placed j ![axis a]) Q) = 0 := by
  rw [← commutator_row hN p w, hc.lie_eq, PauliWord.coeff_zero]

open Chain (offset)

theorem one_site_letters {N : ℕ} (j i : Fin N) (a : Pauli) :
    placed j ![a] i = if i = j then a else .I := by
  by_cases h : i = j
  · subst i
    simpa using placed_at j (![a] : PauliWord 1) (by have := j.pos; omega) 0
  · rw [ite_eq_right h]
    apply placed_miss
    intro d
    fin_cases d
    simpa using h

theorem bond_letters {N : ℕ} (hN : 2 ≤ N) (j i : Fin N) (a b : Pauli) :
    placed j ![a, b] i = if i = j then a else if i = offset j 1 then b else .I := by
  have ne : offset j 1 ≠ j := by
    simpa using (offset_injective j (by omega : 1 < N) (by omega : 0 < N)).not.mpr (by decide)
  by_cases h : i = j
  · subst i
    simpa using placed_at j (![a, b] : PauliWord 2) hN 0
  by_cases h' : i = offset j 1
  · subst i
    simpa [ne] using placed_at j (![a, b] : PauliWord 2) hN 1
  · rw [ite_eq_right h, ite_eq_right h']
    apply placed_miss
    intro d
    fin_cases d <;> simpa using (by first | exact h | exact h')

private theorem sparse_pair_prod {N : ℕ} {j l : Fin N} (ne : j ≠ l) (f : Fin N → ℂ)
    (miss : ∀ i, i ≠ j → i ≠ l → f i = 1) : ∏ i, f i = f j * f l := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ {j, l})]
  · simp [ne]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact miss i (fun e => hi (.inl e)) (fun e => hi (.inr e))

/-- The factor extracted from an oriented bond is a two-site commutator. It
can be evaluated independently of the size and position of the probe. -/
def bondFactor (x y a b : Pauli) : ℂ :=
  x.phase a * y.phase b - a.phase x * b.phase y

theorem bond_response {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (a b : Pauli) (w : PauliWord N)
    (Q : Op (Fin 2) (Fin N)) :
    w.response (placed j ![a, b]) Q = bondFactor (w j) (w (offset j 1)) a b *
      (w.combine (placed j ![a, b])).coeff Q := by
  have ne : offset j 1 ≠ j := by
    simpa using (offset_injective j (by omega : 1 < N) (by omega : 0 < N)).not.mpr (by decide)
  unfold PauliWord.response PauliWord.phase bondFactor
  congr 2
  · rw [sparse_pair_prod ne.symm]
    · simp [bond_letters hN, ne]
    · intro i h₀ h₁
      rw [bond_letters hN, ite_eq_right h₀, ite_eq_right h₁]
      cases w i <;> rfl
  · rw [sparse_pair_prod ne.symm]
    · simp [bond_letters hN, ne]
    · intro i h₀ h₁
      rw [bond_letters hN, ite_eq_right h₀, ite_eq_right h₁]
      cases w i <;> rfl

theorem field_response {N : ℕ} (j : Fin N) (a : Pauli) (w : PauliWord N)
    (Q : Op (Fin 2) (Fin N)) :
    w.response (placed j ![a]) Q = ((w j).phase a - a.phase (w j)) *
      (w.combine (placed j ![a])).coeff Q := by
  unfold PauliWord.response PauliWord.phase
  congr 2
  · rw [Finset.prod_eq_single j]
    · simp [one_site_letters]
    · intro i _ ne
      rw [one_site_letters, ite_eq_right ne]
      cases w i <;> rfl
    · simp
  · rw [Finset.prod_eq_single j]
    · simp [one_site_letters]
    · intro i _ ne
      rw [one_site_letters, ite_eq_right ne]
      cases w i <;> rfl
    · simp

/-- If the two probe letters and the two bond letters are nonidentity, a
nonzero commutator requires exactly one match. Combining the words then
erases precisely the matching site. -/
theorem match_of_bondFactor_ne_zero {x y a b : Pauli}
    (hx : x ≠ .I) (hy : y ≠ .I) (ha : a ≠ .I) (hb : b ≠ .I)
    (nonzero : bondFactor x y a b ≠ 0) : (x = a ∧ y ≠ b) ∨ (x ≠ a ∧ y = b) := by
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp_all [bondFactor, Pauli.phase]

/-- The two sites of any strictly interior bond lie away from the endpoints of
the test interval. Its nonzero commutator would sample a gapped maximal-range
coefficient. The hypothesis on `Q` is exactly the corresponding part of the
highest-range shape theorem. -/
theorem interior_bond_zero {N n : ℕ} (hN : n + 3 ≤ N) (s : Fin N) (v : PauliWord (n + 3))
    (full : ∀ i, v i ≠ .I) (d : Fin (n + 3)) (dl : 0 < d.val) (dr : d.val + 1 < n + 2)
    (a b : Pauli) (ha : a ≠ .I) (hb : b ≠ .I) (Q : Op (Fin 2) (Fin N))
    (gap : ∀ u : PauliWord (n + 3), u 0 ≠ .I → u (Fin.last (n + 2)) ≠ .I →
      (∃ i, u i = .I) → (placed s u).coeff Q = 0) :
    (placed s v).response (placed (offset s d.val) ![a, b]) Q = 0 := by
  let e : Fin (n + 3) := ⟨d.val + 1, by omega⟩
  have off : offset d 1 = e := Fin.ext (Nat.mod_eq_of_lt e.isLt)
  have dn : d ≠ e := fun h => by have eq := congrArg Fin.val h; dsimp [e] at eq; omega
  have ends (i : Fin (n + 3)) (hi : i ≠ d) (hi' : i ≠ e) :
      (v.combine (placed d ![a, b])) i = v i := by
    change (v i).combine (placed d ![a, b] i) = v i
    rw [bond_letters (by omega), off, ite_eq_right hi, ite_eq_right hi']
    cases v i <;> rfl
  have h₀ : (v.combine (placed d ![a, b])) 0 ≠ .I := by
    rw [ends]
    · exact full _
    all_goals intro he; have eq := congrArg Fin.val he; dsimp [e] at eq; omega
  have h₁ : (v.combine (placed d ![a, b])) (Fin.last (n + 2)) ≠ .I := by
    rw [ends]
    · exact full _
    all_goals intro he; have eq := congrArg Fin.val he; dsimp [e] at eq; omega
  rw [bond_response (by omega), offset_add]
  have first := placed_at s v hN d
  have last : placed s v (offset s (d.val + 1)) = v e := placed_at s v hN e
  rw [first, last]
  by_cases z : bondFactor (v d) (v e) a b = 0
  · rw [z, zero_mul]
  have erase : ∃ i, (v.combine (placed d ![a, b])) i = .I := by
    obtain (⟨hx, _⟩ | ⟨_, hy⟩) := match_of_bondFactor_ne_zero (full d) (full e) ha hb z
    · refine ⟨d, ?_⟩
      change (v d).combine (placed d ![a, b] d) = .I
      rw [bond_letters (by omega), ite_eq_left rfl, hx]
      cases a <;> rfl
    · refine ⟨e, ?_⟩
      change (v e).combine (placed d ![a, b] e) = .I
      rw [bond_letters (by omega), off, ite_eq_right (Ne.symm dn), ite_eq_left rfl, hy]
      cases b <;> rfl
  rw [← placed_nested s d (![a, b] : PauliWord 2) (by omega) hN, placed_combine,
    gap _ h₀ h₁ erase, mul_zero]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
