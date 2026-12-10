import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Examples
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation

open Lean4QIntegrability Lean4QIntegrability.HokkyoNonintegrability
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
namespace ReviewChecks

def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  (∀ M : ℕ, ∃ N : ℕ, N ∈ H.sizes ∧ M ≤ N) ∧
  2 ≤ H.dim ∧
  (∀ (N : ℕ) (hN : N ∈ H.sizes),
    Matrix.IsHermitian (H.hamiltonian N hN) ∧
    H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N 2) ∧
  (∃ h : Op (Fin H.dim) (Fin 2),
    Matrix.IsHermitian h ∧
    (∀ (N : ℕ) (hN : N ∈ H.sizes) (h₂ : 2 ≤ N),
      H.hamiltonian N hN = Chain.translationSum .periodic h₂ h) ∧
    (∃ t : Op (Fin H.dim) (Fin 2),
      h - t ∈ Chain.rangeLE (Fin H.dim) .periodic 2 1 ∧
      (∀ A : Op (Fin H.dim) (Fin 2),
        A ∈ Chain.rangeLE (Fin H.dim) .periodic 2 1 →
        Matrix.trace (Matrix.conjTranspose A * t) = 0) ∧
      (∀ X : Matrix (Fin H.dim) (Fin H.dim) ℂ, Matrix.trace X = 0 →
        (Commute t (Op.site X (0 : Fin 2)) → X = 0) ∧
        (Commute t (Op.site X (1 : Fin 2)) → X = 0)) ∧
      (∃ B₂ : ℕ, ∃ hB : 6 ≤ B₂,
        ∀ (N : ℕ) (hN : N ∈ H.sizes) (hBN : B₂ ≤ N) (X : Op (Fin H.dim) (Fin N)),
          (X ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧
           (∀ A : Op (Fin H.dim) (Fin N), A ∈ Chain.rangeLE (Fin H.dim) .periodic N 1 →
             Matrix.trace (Matrix.conjTranspose A * X) = 0) ∧
           H.hamiltonian N hN * X - X * H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N 2) ↔
          ∃ c : ℂ, X = c • Chain.translationSum .periodic (le_trans (by decide : 2 ≤ 6) (le_trans hB hBN)) t)))

def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  ∃ B : ℕ, 6 ≤ B ∧
    ∀ (N : ℕ) (hN : N ∈ H.sizes) (_ : B ≤ N) (Q : Op (Fin H.dim) (Fin N)),
      Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 3 →
      H.hamiltonian N hN * Q - Q * H.hamiltonian N hN ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 →
      Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 2

private theorem rangeAtOne {d : ℕ} (X : Op (Fin d) (Fin 1)) :
    X ∈ Chain.rangeLE (Fin d) .periodic 1 2 := by
  let e := Chain.shift (0 : Fin 1) (le_refl 1)
  have he := embed_eq_self e (fun i => Subsingleton.elim _ _) X
  rw [← he]
  exact Chain.embed_shift_mem_rangeLE (le_refl 1) (by decide)
    (show (0 : Fin 1) ∈ Boundary.periodic.starts 1 1 by simp [Boundary.starts]) X

private theorem bondSumInvariant {d N : ℕ} (hN : 2 ≤ N) (h : Op (Fin d) (Fin 2)) :
    TranslationInvariant (Chain.translationSum .periodic hN h) := by
  let ρ := rot N 1
  let f := fun j : Fin N => Op.embed (Chain.shift j hN) h
  have surj : Function.Surjective ρ := Finite.surjective_of_injective ρ.injective
  let perm := Equiv.ofBijective ρ ⟨ρ.injective, surj⟩
  have entry (j : Fin N) : Op.embed ρ (f j) = f (ρ j) := by
    change Op.embed (rot N 1) (Op.embed (Chain.shift j hN) h) =
      Op.embed (Chain.shift (Chain.offset j 1) hN) h
    rw [Op.embed_embed, shift_trans_rot]
  have fixed : Op.embed ρ (∑ j, f j) = ∑ j, f j := by
    rw [Op.embed_sum]
    simp only [entry]
    exact Equiv.sum_comp perm f
  intro s t
  change (∑ j, f j) (s ∘ ρ) (t ∘ ρ) = (∑ j, f j) s t
  have output := congrArg (fun A : Op (Fin d) (Fin N) => A s t) fixed
  simpa only [Op.embed_apply, ite_eq_left (show ∀ i, (∀ a, ρ a ≠ i) → s i = t i from
    fun i hi => by obtain ⟨a, ha⟩ := surj i; exact (hi a ha).elim)] using output

theorem applicableIff (H : ChainFamily .periodic) : criterion.applicable H ↔ refApplicable H := by
  constructor
  · rintro ⟨dim, unbounded, symm, h, u, ⟨herm, sums⟩, ⟨res, perp⟩, inj, unique⟩
    refine ⟨unbounded, dim, ?_, h, herm, fun N hN h₂ => (sums N hN h₂).symm,
      u, res, perp, inj, unique⟩
    intro N hN
    refine ⟨(symm N hN).1, ?_⟩
    by_cases h₂ : 2 ≤ N
    · rw [← sums N hN h₂]
      exact Chain.translationSum_mem_rangeLE h₂ (le_refl 2) _
    · have hp := H.positive N hN
      obtain rfl : N = 1 := by omega
      exact rangeAtOne _
  · rintro ⟨unbounded, dim, symm, h, herm, sums, u, res, perp, inj, unique⟩
    refine ⟨dim, unbounded, ?_, h, u, ⟨herm, fun N hN h₂ => (sums N hN h₂).symm⟩,
      ⟨res, perp⟩, inj, unique⟩
    intro N hN
    refine ⟨(symm N hN).1, ?_⟩
    by_cases h₂ : 2 ≤ N
    · rw [sums N hN h₂]
      exact bondSumInvariant h₂ h
    · have hp := H.positive N hN
      obtain rfl : N = 1 := by omega
      intro s t
      have fixed (v : Fin 1 → Fin H.dim) : (fun j => v (Chain.offset j 1)) = v :=
        funext fun j => congrArg v (Subsingleton.elim _ _)
      rw [fixed s, fixed t]

theorem propertyIff (H : ChainFamily .periodic) : criterion.property H ↔ refProperty H :=
  Iff.rfl

theorem cofinalWitnesses {H : ChainFamily .periodic}
    (w : ∀ M : ℕ, ∃ N, ∃ hN : N ∈ H.sizes, M ≤ N ∧
      ∃ Q ∈ Chain.rangeLE (Fin H.dim) .periodic N 3,
        Q ∉ Chain.rangeLE (Fin H.dim) .periodic N 2 ∧
        ⁅H.hamiltonian N hN, Q⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N 1 ∧
        ⁅H.hamiltonian N hN, Q⁆ ∉ Chain.rangeLE (Fin H.dim) .periodic N 0) :
    ¬ criterion.property H := not_of_cofinal_range_one w

theorem finiteExceptions {H : ChainFamily .periodic} (finite : (exceptionalSizes H).Finite) :
    criterion.property H := of_finite_exceptions finite

end ReviewChecks
