module

public import Lean4QIntegrability.Models.XXZ.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Lean4QIntegrability.XXZ

/-- The field vanishes at every site of every chain length. -/
def zeroField (p : Parameters) : Prop :=
  ∀ (N : ℕ) (j : Fin N), p.h N j = 0

/-- The zero-field XX chain. -/
def xx (p : Parameters) : Prop :=
  zeroField p ∧ p.Δ = 0

/-- The zero-field isotropic chain. -/
def xxx (p : Parameters) : Prop :=
  zeroField p ∧ p.Δ = 1

/-- The zero-field chain in the easy-plane regime `Δ = cos γ` with `0 < γ < π`. -/
def zeroFieldEasyPlane (p : Parameters) : Prop :=
  zeroField p ∧ ∃ γ : ℝ, 0 < γ ∧ γ < Real.pi ∧ p.Δ = Real.cos γ

/-- One amplitude `hs` with `hs * Δ ≠ 0` gives the field `(-1) ^ j * hs` at every site of
every positive even chain length. The profiles at odd lengths are not restricted. -/
def staggeredField (p : Parameters) : Prop :=
  ∃ hs : ℝ, hs * p.Δ ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs

/-- The chain lengths of the staggered-field subdomain: the even ones. -/
def staggeredFieldSizes : Set ℕ :=
  {N | Even N}

theorem xx_zeroField {p : Parameters} (h : xx p) : zeroField p := h.1

theorem xxx_zeroField {p : Parameters} (h : xxx p) : zeroField p := h.1

theorem zeroFieldEasyPlane_zeroField {p : Parameters} (h : zeroFieldEasyPlane p) :
    zeroField p := h.1

/-- The XX chain is the easy-plane point `γ = π / 2`. -/
theorem xx_zeroFieldEasyPlane {p : Parameters} (h : xx p) : zeroFieldEasyPlane p :=
  ⟨h.1, Real.pi / 2, by positivity, by linarith [Real.pi_pos], by rw [h.2, Real.cos_pi_div_two]⟩

end Lean4QIntegrability.XXZ
