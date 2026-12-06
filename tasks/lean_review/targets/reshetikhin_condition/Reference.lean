import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Core.Spin.Pauli
import Mathlib.Algebra.BigOperators.Fin
open Lean4QIntegrability Lean4QIntegrability.ReshetikhinCondition
namespace ReviewChecks

def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  2 ≤ H.dim ∧
  (∀ (M : ℕ), ∃ (N : ℕ), N ∈ H.sizes ∧ M ≤ N) ∧
  (∃ (h : Op (Fin H.dim) (Fin 2)),
    Matrix.IsHermitian h ∧
    ∀ (N : ℕ) (hN : N ∈ H.sizes) (h₂ : 2 ≤ N),
      Chain.translationSum .periodic h₂ h = H.hamiltonian N hN)

def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  ∃ (h : Op (Fin H.dim) (Fin 2)),
    (Matrix.IsHermitian h ∧
      ∀ (N : ℕ) (hN : N ∈ H.sizes) (h₂ : 2 ≤ N),
        Chain.translationSum .periodic h₂ h = H.hamiltonian N hN) ∧
    ∃ (K : Op (Fin H.dim) (Fin 2)),
      let e12 := Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)
      let e23 := Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)
      let h12 := Op.embed e12 h
      let h23 := Op.embed e23 h
      let C := h12 * h23 - h23 * h12
      (h12 + h23) * C - C * (h12 + h23) = Op.embed e23 K - Op.embed e12 K

theorem applicableIff (H : ChainFamily .periodic) : criterion.applicable H ↔ refApplicable H :=
  Iff.rfl

theorem propertyIff (H : ChainFamily .periodic) : criterion.property H ↔ refProperty H :=
  Iff.rfl

theorem commuting (H : ChainFamily .periodic) (h : Op (Fin H.dim) (Fin 2))
    (gen : IsBondDensity H h) (comm : Commute (leftBond h) (rightBond h)) :
    criterion.property H := of_commuting gen comm

theorem exchange (d : ℕ) : LocalIdentity (swapDensity d) (2 • swapDensity d) := swap_localIdentity d

/-- A ring of two sites has two directed bonds, and the density is summed on both. -/
theorem twoDirectedBonds {d : ℕ} (h : Op (Fin d) (Fin 2)) (s t : Fin 2 → Fin d) :
    Chain.translationSum .periodic (N := 2) (by decide) h s t =
      h ![s 0, s 1] ![t 0, t 1] + h ![s 1, s 0] ![t 1, t 0] := by
  have on0 (u : Fin 2 → Fin d) : u ∘ Chain.shift (0 : Fin 2) (le_refl 2) = ![u 0, u 1] := by
    funext a
    fin_cases a <;> rfl
  have on1 (u : Fin 2 → Fin d) : u ∘ Chain.shift (1 : Fin 2) (le_refl 2) = ![u 1, u 0] := by
    funext a
    fin_cases a <;> rfl
  have off (j : Fin 2) : ∀ i, (∀ a, Chain.shift j (le_refl 2) a ≠ i) → s i = t i := by
    intro i hi
    exfalso
    fin_cases j <;> fin_cases i <;> first | exact hi 0 rfl | exact hi 1 rfl
  simp only [Chain.translationSum, Boundary.starts, Fin.sum_univ_two, Matrix.add_apply,
    Op.embed_apply, ite_eq_left (off _), on0, on1]

theorem alternating (d : ℕ) (hd : 2 ≤ d) : ¬ criterion.applicable (alternatingFamily d) :=
  alternating_outside d hd

theorem alternatingPropertyFails : ¬ criterion.property (alternatingFamily 2) := by
  rintro ⟨h, gen, _⟩
  apply alternating_outside 2 (by decide)
  refine ⟨by decide, ?_, h, gen⟩
  exact fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩

/-- The independent reviewer’s family allows size one and all positive even sizes. -/
private noncomputable def evenRingFamily : ChainFamily .periodic where
  dim := 2
  sizes := {N | N = 1 ∨ (0 < N ∧ Even N)}
  positive N allowed := by
    obtain h | ⟨h, _⟩ := allowed
    · exact h ▸ Nat.zero_lt_one
    · exact h
  hamiltonian N _ := if h : N = 1 then
    Op.site Pauli.X.matrix ⟨0, by omega⟩
    else (3 * (N : ℂ)) • 1

theorem evenRingCandidate :
    criterion.applicable evenRingFamily ∧ criterion.property evenRingFamily := by
  let h : Op (Fin 2) (Fin 2) := (3 : ℂ) • 1
  have gen : IsBondDensity evenRingFamily h := by
    constructor
    · change ((3 : ℂ) • (1 : Op (Fin 2) (Fin 2))).conjTranspose = (3 : ℂ) • 1
      simp [Matrix.conjTranspose_smul]
    · intro N _ h₂
      change Chain.translationSum .periodic h₂ h = evenRingFamily.hamiltonian N _
      simp [evenRingFamily, show N ≠ 1 by omega, h, Chain.translationSum, Boundary.starts,
        Op.embed_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
  have unbounded : ∀ m : ℕ, ∃ N ∈ evenRingFamily.sizes, m ≤ N := by
    intro m
    exact ⟨(m+1)+(m+1), Or.inr ⟨by omega, ⟨m+1, rfl⟩⟩, by omega⟩
  refine ⟨⟨by decide, unbounded, h, gen⟩, h, gen, 0, ?_⟩
  change LocalIdentity ((3 : ℂ) • (1 : Op (Fin 2) (Fin 2))) 0
  simp [LocalIdentity, leftBond, rightBond, Op.embed_smul, Ring.lie_def]

end ReviewChecks
