module

public import Lean4QIntegrability.Core.LocalCharge.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Lean4QIntegrability.Locality

open Module

variable {E : Type*} [Ring E] [Algebra ℂ E]

/-- Scalar and Hamiltonian terms. They can be linearly dependent. -/
noncomputable def trivialCharges (H : E) : Submodule ℂ E :=
  Submodule.span ℂ {1, H}

theorem mem_trivialCharges {H Q : E} :
    Q ∈ trivialCharges H ↔ ∃ a b : ℂ, a • (1 : E) + b • H = Q :=
  Submodule.mem_span_pair

/-- A conserved operator outside the span of the identity and the Hamiltonian. -/
def HasNontrivialCharge (F : Locality E) (H : E) (k : ℕ) : Prop :=
  ∃ Q ∈ F.space k, Commute H Q ∧ Q ∉ trivialCharges H

theorem hasNontrivialCharge_mono (F : Locality E) (H : E) :
    Monotone (F.HasNontrivialCharge H) := by
  rintro _ _ h ⟨Q, hQ, hc, hn⟩
  exact ⟨Q, F.mono h hQ, hc, hn⟩

theorem hasNontrivialCharge_iff {F : Locality E} {H : E} {k : ℕ} :
    F.HasNontrivialCharge H k ↔ ¬ (F.charges H).space k ≤ trivialCharges H := by
  change _ ↔ ¬ (↑((F.charges H).space k) : Set E) ⊆ ↑(trivialCharges H)
  rw [Set.not_subset]
  simp only [SetLike.mem_coe, mem_charges, HasNontrivialCharge, and_assoc]

variable [FiniteDimensional ℂ E]

/-- Dimension modulo the trivial charges present at this particular range.
This formula also covers scalar Hamiltonians and ranges below that of H. -/
noncomputable def chargeDimension (F : Locality E) (H : E) (k : ℕ) : ℕ :=
  let Z := (F.charges H).space k
  finrank ℂ Z - finrank ℂ ↥(Z ⊓ trivialCharges H)

/-- Equivalently, count the extra dimensions after adjoining the trivial terms. -/
theorem chargeDimension_eq_finrank_sup (F : Locality E) (H : E) (k : ℕ) :
    F.chargeDimension H k =
      finrank ℂ ↥((F.charges H).space k ⊔ trivialCharges H) - finrank ℂ (trivialCharges H) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq ((F.charges H).space k) (trivialCharges H)
  unfold chargeDimension
  dsimp only
  omega

/-- Compare two definitions of locality, possibly at different ranges. -/
theorem chargeDimension_le {F G : Locality E} {H : E} {k l : ℕ}
    (h : (F.charges H).space k ≤ (G.charges H).space l) :
    F.chargeDimension H k ≤ G.chargeDimension H l := by
  rw [chargeDimension_eq_finrank_sup, chargeDimension_eq_finrank_sup]
  exact Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup h le_rfl)) _

theorem chargeDimension_mono (F : Locality E) (H : E) :
    Monotone (F.chargeDimension H) :=
  fun _ _ h => chargeDimension_le ((F.charges H).mono h)

theorem chargeDimension_eq_zero_iff {F : Locality E} {H : E} {k : ℕ} :
    F.chargeDimension H k = 0 ↔ (F.charges H).space k ≤ trivialCharges H := by
  rw [chargeDimension_eq_finrank_sup, Nat.sub_eq_zero_iff_le]
  have h : trivialCharges H ≤ (F.charges H).space k ⊔ trivialCharges H := le_sup_right
  constructor
  · intro hd
    have heq := Submodule.eq_of_le_of_finrank_eq h
      (le_antisymm (Submodule.finrank_mono h) hd)
    exact sup_eq_right.mp heq.symm
  · intro hle
    rw [sup_eq_right.mpr hle]

theorem chargeDimension_pos_iff {F : Locality E} {H : E} {k : ℕ} :
    0 < F.chargeDimension H k ↔ F.HasNontrivialCharge H k := by
  rw [Nat.pos_iff_ne_zero, Ne, chargeDimension_eq_zero_iff, hasNontrivialCharge_iff]

end Lean4QIntegrability.Locality
