module

public import Lean4QIntegrability.Models.RydbergBlockade4.Basic

@[expose] public section

namespace Lean4QIntegrability.RydbergBlockade4

/-- Unrestricted real parameters. -/
def all (_ : Parameters) : Prop := True

def diagonal (p : Parameters) : Prop :=
  p.a = 0 ∧ p.b = 0 ∧ p.k = 0

def hardBoson (p : Parameters) : Prop :=
  p.a ≠ 0 ∧ p.b = 0 ∧ p.w = 0 ∧ p.k = 0

def pxp (p : Parameters) : Prop :=
  p.a ≠ 0 ∧ p.b = 0 ∧ p.u = 0 ∧ p.v = 0 ∧ p.w = 0 ∧ p.k = 0

def rsos (p : Parameters) : Prop :=
  hardBoson p ∧ p.a ^ 2 = p.v * (p.u + p.v)

def rangeFour (p : Parameters) : Prop :=
  (p.a, p.b, p.k) ≠ (0, 0, 0) ∧ (p.b, p.w, p.k) ≠ (0, 0, 0)

def constrainedXXZ (p : Parameters) : Prop :=
  p.a = 0 ∧ p.b = 0 ∧ p.w = 0 ∧ p.k ≠ 0

/-- The parameter vector `λ γ(z)`. The subdomain excludes every pole and zero scale. -/
noncomputable def scaledGolden (z c : ℝ) : Parameters :=
  let h := z ^ 2 - 1
  let g := 2 * z ^ 2 / (1 - z ^ 2)
  let y := (1 - 7 * z ^ 4 + 2 * z ^ 6) / (z ^ 2 * (z ^ 2 - 1))
  ⟨c * (-1 / z), c * (z / 2), c * (y - 3 * h - 4 * g), c * (h + 2 * g), c * g, c⟩

def doubleGolden (p : Parameters) : Prop :=
  ∃ z : ℝ, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ ∃ c : ℝ, c ≠ 0 ∧ p = scaledGolden z c

/-- A nonzero hopping amplitude witnesses both inequalities. -/
theorem rangeFour_of_hopping {p : Parameters} (hk : p.k ≠ 0) : rangeFour p := by
  simp [rangeFour, hk]

theorem pxp.hardBoson {p : Parameters} (h : pxp p) : hardBoson p := by
  obtain ⟨ha, hb, _, _, hw, hk⟩ := h
  exact ⟨ha, hb, hw, hk⟩

theorem rsos.hardBoson {p : Parameters} (h : rsos p) : hardBoson p :=
  h.1

theorem constrainedXXZ.rangeFour {p : Parameters} (h : constrainedXXZ p) : rangeFour p :=
  rangeFour_of_hopping h.2.2.2

theorem doubleGolden.rangeFour {p : Parameters} (h : doubleGolden p) : rangeFour p := by
  obtain ⟨z, _, _, _, c, hc, rfl⟩ := h
  exact rangeFour_of_hopping hc

/-- Every parameter belongs to exactly one of the three principal subdomains. -/
theorem partition (p : Parameters) :
    (diagonal p ∨ hardBoson p ∨ rangeFour p) ∧
    ¬ (diagonal p ∧ hardBoson p) ∧ ¬ (diagonal p ∧ rangeFour p) ∧
    ¬ (hardBoson p ∧ rangeFour p) := by
  simp only [diagonal, hardBoson, rangeFour, ne_eq, Prod.mk.injEq]
  grind

end Lean4QIntegrability.RydbergBlockade4
