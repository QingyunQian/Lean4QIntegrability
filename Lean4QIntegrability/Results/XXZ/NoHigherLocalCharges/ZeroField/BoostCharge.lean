module

public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Basic
public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Mathlib.Algebra.Lie.OfAssociative

/-! A bond density that satisfies the Reshetikhin identity gives a conserved quantity of range
three on every ring of at least four sites.

Let `h_j` be the density on the bond `j, j + 1` of the ring and `c_j = [h_j, h_{j+1}]`. Bonds
that share no site commute (`commute_embed_of_disjoint`), so `[H, h_j] = c_{j-1} - c_j`. With
the Jacobi identity and `[h_{j-1}, h_{j+1}] = 0`,

`[H, c_j] = [h_j + h_{j+1}, c_j] + g_{j-1} - g_j`, where `g_j = [h_j, [h_{j+1}, h_{j+2}]]`.

The identity `[h_j + h_{j+1}, c_j] = K_{j+1} - K_j` turns the first term into a difference as
well, and both differences cancel in the sum over the ring (`lie_sum_adjacent`). Four sites
are needed for the bonds `j - 1` and `j + 1` to be disjoint. -/

@[expose] public section

namespace Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField

open Chain (offset shift)
open ReshetikhinCondition (leftBond rightBond LocalIdentity)

/-! ### Operators on disjoint sites -/

section Disjoint

variable {B ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ]
  [DecidableEq B] [Fintype B]

/-- The product of two operators on disjoint sets of sites, entry by entry. -/
theorem embed_mul_embed_apply (e : κ ↪ ι) (f : μ ↪ ι) (disjoint : ∀ a c, e a ≠ f c)
    (A : Op B κ) (C : Op B μ) (s t : ι → B) :
    (Op.embed e A * Op.embed f C) s t =
      if ∀ i, (∀ a, e a ≠ i) → (∀ c, f c ≠ i) → s i = t i then
        A (s ∘ e) (t ∘ e) * C (s ∘ f) (t ∘ f) else 0 := by
  classical
  -- The only intermediate state: `t` on the sites of `e` and `s` elsewhere.
  let u : ι → B := fun i => if ∃ a, e a = i then t i else s i
  have off (i : ι) (hi : ∀ a, e a ≠ i) : u i = s i := by
    have none : ¬ ∃ a, e a = i := fun ⟨a, ha⟩ => hi a ha
    simp only [u, none, ite_false]
  have on (a : κ) : u (e a) = t (e a) := by
    have some : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [u, some, ite_true]
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · have first : ∀ i, (∀ a, e a ≠ i) → s i = u i := fun i hi => (off i hi).symm
    have ue : u ∘ e = t ∘ e := funext on
    have uf : u ∘ f = s ∘ f := funext fun c => off (f c) fun a => disjoint a c
    have cond : (∀ i, (∀ c, f c ≠ i) → u i = t i) ↔
        ∀ i, (∀ a, e a ≠ i) → (∀ c, f c ≠ i) → s i = t i := by
      constructor
      · intro h i hi hf
        rw [← off i hi]
        exact h i hf
      · intro h i hf
        by_cases hi : ∃ a, e a = i
        · obtain ⟨a, rfl⟩ := hi
          exact on a
        · rw [off i (not_exists.mp hi)]
          exact h i (not_exists.mp hi) hf
    rw [Op.embed_apply, ite_eq_left first, Op.embed_apply, ue, uf]
    by_cases c : ∀ i, (∀ a, e a ≠ i) → (∀ c, f c ≠ i) → s i = t i
    · rw [ite_eq_left c, ite_eq_left (cond.mpr c)]
    · rw [ite_eq_right c, ite_eq_right fun h => c (cond.mp h), mul_zero]
  · intro v _ hv
    rw [Op.embed_apply, Op.embed_apply]
    by_cases h₁ : ∀ i, (∀ a, e a ≠ i) → s i = v i
    · by_cases h₂ : ∀ i, (∀ c, f c ≠ i) → v i = t i
      · refine (hv (funext fun i => ?_)).elim
        by_cases hi : ∃ a, e a = i
        · obtain ⟨a, rfl⟩ := hi
          rw [on a]
          exact h₂ _ fun c h => disjoint a c h.symm
        · rw [off i (not_exists.mp hi)]
          exact (h₁ i (not_exists.mp hi)).symm
      · rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Operators that act on disjoint sets of sites commute. -/
theorem commute_embed_of_disjoint (e : κ ↪ ι) (f : μ ↪ ι) (disjoint : ∀ a c, e a ≠ f c)
    (A : Op B κ) (C : Op B μ) : Commute (Op.embed e A) (Op.embed f C) := by
  change Op.embed e A * Op.embed f C = Op.embed f C * Op.embed e A
  ext s t
  have swap : (∀ i, (∀ c, f c ≠ i) → (∀ a, e a ≠ i) → s i = t i) ↔
      ∀ i, (∀ a, e a ≠ i) → (∀ c, f c ≠ i) → s i = t i :=
    ⟨fun h i a c => h i c a, fun h i c a => h i a c⟩
  rw [embed_mul_embed_apply e f disjoint,
    embed_mul_embed_apply f e fun c a h => disjoint a c h.symm]
  simp only [swap, mul_comm]

end Disjoint

/-! ### The sum over a ring of bonds -/

section Telescoping

variable {L ι : Type*} [LieRing L] [Fintype ι]

/-- Summing the Jacobi identity leaves just the adjacent three-site source. -/
theorem lie_sum_adjacent_eq (σ : Equiv.Perm ι) (x : ι → L)
    (one : ∀ j, σ j ≠ j) (two : ∀ j, σ (σ j) ≠ j) (three : ∀ j, σ (σ (σ j)) ≠ j)
    (far : ∀ j l, l ≠ j → σ l ≠ j → l ≠ σ j → ⁅x l, x j⁆ = 0) :
    ⁅∑ l, x l, ∑ j, ⁅x j, x (σ j)⁆⁆ = ∑ j, ⁅x j + x (σ j), ⁅x j, x (σ j)⁆⁆ := by
  classical
  -- `[H, x_j] = [x_{j-1}, x_j] + [x_{j+1}, x_j]`.
  have current (j : ι) : ⁅∑ l, x l, x j⁆ = ⁅x (σ.symm j), x j⁆ + ⁅x (σ j), x j⁆ := by
    rw [sum_lie]
    refine Finset.sum_eq_add (σ.symm j) (σ j) ?_ ?_ ?_ ?_
    · intro h
      apply two (σ.symm j)
      rw [σ.apply_symm_apply]
      exact h.symm
    · intro l _ hl
      by_cases same : l = j
      · rw [same, lie_self]
      · exact far j l same (fun h => hl.1 (by rw [← h, σ.symm_apply_apply])) hl.2
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro h
      exact absurd (Finset.mem_univ _) h
  let g : ι → L := fun j => ⁅x j, ⁅x (σ j), x (σ (σ j))⁆⁆
  have each (j : ι) :
      ⁅∑ l, x l, ⁅x j, x (σ j)⁆⁆ =
        ⁅x j + x (σ j), ⁅x j, x (σ j)⁆⁆ + (g (σ.symm j) - g j) := by
    have apart : ⁅x (σ.symm j), x (σ j)⁆ = 0 :=
      far (σ j) (σ.symm j)
        (fun h => two (σ.symm j) (by rw [σ.apply_symm_apply]; exact h.symm))
        (by rw [σ.apply_symm_apply]; exact (one j).symm)
        (fun h => three (σ.symm j) (by rw [σ.apply_symm_apply]; exact h.symm))
    have first : ⁅⁅x (σ.symm j), x j⁆, x (σ j)⁆ = g (σ.symm j) := by
      simp only [g, σ.apply_symm_apply]
      rw [lie_lie, apart, lie_zero, sub_zero]
    have second : ⁅⁅x (σ j), x j⁆, x (σ j)⁆ = ⁅x (σ j), ⁅x j, x (σ j)⁆⁆ := by
      rw [← lie_skew (x j) (x (σ j)), lie_neg, lie_skew]
    have third : ⁅x j, ⁅x (σ (σ j)), x (σ j)⁆⁆ = -g j := by
      simp only [g]
      rw [← lie_skew (x (σ j)) (x (σ (σ j))), lie_neg, neg_neg]
    rw [leibniz_lie, current j, current (σ j), σ.symm_apply_apply, add_lie, lie_add, first,
      second, third, add_lie]
    abel
  rw [lie_sum, Finset.sum_congr rfl fun j _ => each j, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Equiv.sum_comp σ.symm g, sub_self, add_zero]

/-- Elements `x j` indexed by the bonds of a ring with successor `σ`, in which only neighbours
fail to commute. If `[x_j + x_{σ j}, [x_j, x_{σ j}]]` is a difference `k_{σ j} - k_j`, then
`∑_j [x_j, x_{σ j}]` commutes with `∑_j x_j`. -/
theorem lie_sum_adjacent (σ : Equiv.Perm ι) (x k : ι → L)
    (one : ∀ j, σ j ≠ j) (two : ∀ j, σ (σ j) ≠ j) (three : ∀ j, σ (σ (σ j)) ≠ j)
    (far : ∀ j l, l ≠ j → σ l ≠ j → l ≠ σ j → ⁅x l, x j⁆ = 0)
    (identity : ∀ j, ⁅x j + x (σ j), ⁅x j, x (σ j)⁆⁆ = k (σ j) - k j) :
    ⁅∑ l, x l, ∑ j, ⁅x j, x (σ j)⁆⁆ = 0 := by
  rw [lie_sum_adjacent_eq σ x one two three far]
  simp_rw [identity]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ k, sub_self]

end Telescoping

/-! ### The charge of range three -/

section Ring

-- The commutator of a ring as a Lie bracket, for the lemmas on sums and the Jacobi identity.
attribute [local instance] LieRing.ofAssociativeRing

variable {d N : ℕ}

/-- One step around the ring, as a permutation of its sites. -/
noncomputable def next (N : ℕ) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun j => offset j 1)
    (Finite.injective_iff_bijective.mp fun i j h => (offset_start_injective 1 i j).mp h)

@[simp] theorem next_apply (j : Fin N) : next N j = offset j 1 := rfl

/-- The first bond of a block of three sites at `j` is the bond at `j`. -/
theorem embed_leftBond (h₂ : 2 ≤ N) (h₃ : 3 ≤ N) (j : Fin N) (A : Op (Fin d) (Fin 2)) :
    Op.embed (shift j h₃) (leftBond A) = Op.embed (shift j h₂) A := by
  rw [leftBond, Op.embed_embed]
  congr 1
  ext a
  fin_cases a <;> simp

/-- The second bond of a block of three sites at `j` is the bond at `j + 1`. -/
theorem embed_rightBond (h₂ : 2 ≤ N) (h₃ : 3 ≤ N) (j : Fin N) (A : Op (Fin d) (Fin 2)) :
    Op.embed (shift j h₃) (rightBond A) = Op.embed (shift (offset j 1) h₂) A := by
  rw [rightBond, Op.embed_embed]
  congr 1
  ext a
  fin_cases a <;> simp [offset_add]

theorem embed_lie {κ ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ↪ ι) (A C : Op (Fin d) κ) : Op.embed e ⁅A, C⁆ = ⁅Op.embed e A, Op.embed e C⁆ := by
  simp only [Ring.lie_def, Op.embed_sub, Op.embed_mul]

/-- The sum over the ring of `[h_{12}, h_{23}]` is the sum of the commutators of
neighbouring bonds. -/
theorem translationSum_lie_bonds (h₂ : 2 ≤ N) (h₃ : 3 ≤ N) (h : Op (Fin d) (Fin 2)) :
    Chain.translationSum .periodic h₃ ⁅leftBond h, rightBond h⁆ =
      ∑ j : Fin N, ⁅Op.embed (shift j h₂) h, Op.embed (shift (next N j) h₂) h⁆ := by
  simp only [Chain.translationSum, Boundary.starts, embed_lie, embed_leftBond h₂ h₃,
    embed_rightBond h₂ h₃, next_apply]

/-- The commutator of the global bond sum with the adjacent-bond charge equals the
periodic sum of the three-site source, including on the four-site ring. -/
theorem lie_translationSum_lie_bonds (hN : 4 ≤ N) (h : Op (Fin d) (Fin 2)) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h,
      Chain.translationSum .periodic (by omega : 3 ≤ N) ⁅leftBond h, rightBond h⁆⁆ =
      Chain.translationSum .periodic (by omega : 3 ≤ N)
        ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ := by
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  have distinct (j : Fin N) {a : ℕ} (ha : a < N) (pos : a ≠ 0) : offset j a ≠ j := by
    intro e
    have e' : offset j a = offset j 0 := by rw [e, Chain.offset_zero]
    exact pos ((offset_injective j ha (by omega)).mp e')
  rw [translationSum_lie_bonds h₂ h₃]
  simp only [Chain.translationSum, Boundary.starts, embed_lie, Op.embed_add,
    embed_leftBond h₂ h₃, embed_rightBond h₂ h₃]
  apply lie_sum_adjacent_eq (next N) (fun j => Op.embed (shift j h₂) h)
  · exact fun j => distinct j (by omega) one_ne_zero
  · intro j
    simp only [next_apply, offset_add]
    exact distinct j (by omega) (by decide)
  · intro j
    simp only [next_apply, offset_add]
    exact distinct j (by omega) (by decide)
  · intro j l ne before after
    refine (commute_embed_of_disjoint _ _ (fun a c => ?_) h h).lie_eq
    fin_cases a <;> fin_cases c
    · simpa using ne
    · simpa using after
    · simpa using before
    · simpa using fun e => ne ((offset_start_injective 1 l j).mp e)

/-- A bond density with `[h_{12} + h_{23}, [h_{12}, h_{23}]] = K_{23} - K_{12}` gives the
conserved quantity `∑_j [h_j, h_{j+1}]` on every ring of at least four sites. -/
theorem commute_translationSum_lie_bonds (hN : 4 ≤ N) {h K : Op (Fin d) (Fin 2)}
    (identity : LocalIdentity h K) :
    Commute (Chain.translationSum .periodic (show 2 ≤ N by omega) h)
      (Chain.translationSum .periodic (show 3 ≤ N by omega) ⁅leftBond h, rightBond h⁆) := by
  rw [commute_iff_lie_eq, lie_translationSum_lie_bonds hN, identity]
  have two : 2 ≤ N := by omega
  have three : 3 ≤ N := by omega
  simp only [Chain.translationSum, Boundary.starts, Op.embed_sub, embed_leftBond two three,
    embed_rightBond two three, Finset.sum_sub_distrib, ← next_apply]
  rw [Equiv.sum_comp (next N) (fun j => Op.embed (shift j two) K), sub_self]

end Ring

end Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
