module

public import Lean4QIntegrability.Criteria.CompressedLocalConservedQuantityHierarchy.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace Lean4QIntegrability.CompressedLocalConservedQuantityHierarchy

variable {b : Boundary} {H : PhysicalChainFamily b}

/-- A simultaneous choice at the even ranges from four to half the length suffices. -/
theorem of_even_ranges (hr : Locality.IsInteractionRange H.sizes H.withinRange 2)
    (even : ∀ L (hL : L ∈ H.sizes),
      ∃ Q : {k : ℕ // Even k ∧ 4 ≤ k ∧ k ≤ L / 2} → H.Phys L hL,
        (∀ k, (Q k).IsHermitian ∧ (H.locality L hL).ExactRange (Q k) k.val ∧
          Commute (H.hamiltonian L hL) (Q k)) ∧ ∀ k j, Commute (Q k) (Q j)) :
    Satisfies H := by
  refine ⟨2, hr, fun a => 2 * a + 2, fun a => 2 * (2 * a + 2), by decide,
    fun a _ => ⟨by dsimp; omega, le_rfl⟩, ?_⟩
  intro L hL
  obtain ⟨Q, hQ, pair⟩ := even L hL
  let index (a : Available (fun a => 2 * (2 * a + 2)) L) :
      {k : ℕ // Even k ∧ 4 ≤ k ∧ k ≤ L / 2} :=
    ⟨2 * a.val + 2, ⟨a.val + 1, by omega⟩, by have := a.property.1; omega,
      by have := a.property.2; dsimp at this; omega⟩
  exact ⟨fun a => Q (index a), fun a => hQ (index a), fun a c => pair (index a) (index c)⟩

/-- The second index can be available before the first. A gap above the first range
would only strengthen the bound on the third threshold. -/
theorem available_at_twelve {k B : ℕ → ℕ}
    (step : ∀ a, 1 ≤ a → k a < k (a + 1) ∧ 2 * k a ≤ B a)
    (first : k 1 = 5) (late : B 1 = 15) (early : B 2 = 12) (a : ℕ) :
    (∃ i : Available B 12, i.val = a) ↔ a = 2 := by
  have bound (i : ℕ) (hi : 1 ≤ i) : i + 4 ≤ k i := by
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ j hj ih => have := (step j hj).1; omega
  constructor
  · rintro ⟨⟨i, hi, reached⟩, rfl⟩
    change i = 2
    have := (step i hi).2
    have := bound i hi
    by_cases h : i = 1
    · subst i; omega
    · omega
  · rintro rfl
    exact ⟨⟨2, by decide, early.le⟩, rfl⟩

/-- With one physical basis state per length, every physical operator is already a scalar. -/
theorem not_of_one_dimensional (unbounded : ∀ m : ℕ, ∃ L ∈ H.sizes, m ≤ L)
    (one : ∀ L hL, Fintype.card (H.Basis L hL) = 1) : ¬ Satisfies H := by
  rintro ⟨_, _, range, threshold, _, _, witnesses⟩
  obtain ⟨L, hL, large⟩ := unbounded (threshold 1)
  obtain ⟨Q, hQ, _⟩ := witnesses L hL
  let a : Available threshold L := ⟨1, le_rfl, large⟩
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (one L hL)
  have scalar : Q a = Q a i i • (1 : H.Phys L hL) := by
    ext x y
    rw [hi x, hi y, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  apply (hQ a).2.1.2.2
  rw [scalar]
  exact Submodule.smul_mem _ _ (H.one_mem_localSpace L hL _)

end Lean4QIntegrability.CompressedLocalConservedQuantityHierarchy
