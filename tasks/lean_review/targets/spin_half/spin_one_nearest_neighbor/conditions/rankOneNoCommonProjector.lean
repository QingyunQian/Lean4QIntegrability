import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Mathlib.Tactic.FieldSimp

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let X := Spin.sx 2; let Y := Spin.sy 2; let Z := Spin.sz 2; let V : Spin.Mat 2 := (p.v 0 : ℂ) • X + (p.v 1 : ℂ) • Y + (p.v 2 : ℂ) • Z + (p.v 3 : ℂ) • (X^2 - Y^2) + (p.v 4 : ℂ) • ((3 : ℂ) • (Z^2) - (2 : ℂ) • (1 : Spin.Mat 2)) + (p.v 5 : ℂ) • (X*Y + Y*X) + (p.v 6 : ℂ) • (Y*Z + Z*Y) + (p.v 7 : ℂ) • (Z*X + X*Z); (∀ i j : Fin 8, p.K i j = p.K j i) ∧ (∀ i j : Fin 8, (3 ≤ i.val ∨ 3 ≤ j.val) → p.K i j = 0) ∧ (∃ c : Fin 8, (∃ i : Fin 8, p.K i c ≠ 0) ∧ (∀ j : Fin 8, ∃ t : ℝ, ∀ i : Fin 8, p.K i j = t * p.K i c) ∧ ¬ (∃ P : Spin.Mat 2, Matrix.IsHermitian P ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Commute P ((p.K 0 c : ℂ) • X + (p.K 1 c : ℂ) • Y + (p.K 2 c : ℂ) • Z) ∧ Commute P V))

/-- The eight terms in the reference are the potential in the catalog basis. -/
theorem spelled_potential (p : Parameters) :
    (p.v 0 : ℂ) • Spin.sx 2 + (p.v 1 : ℂ) • Spin.sy 2 + (p.v 2 : ℂ) • Spin.sz 2 +
      (p.v 3 : ℂ) • (Spin.sx 2 ^ 2 - Spin.sy 2 ^ 2) +
      (p.v 4 : ℂ) • ((3 : ℂ) • (Spin.sz 2 ^ 2) - (2 : ℂ) • (1 : Spin.Mat 2)) +
      (p.v 5 : ℂ) • (Spin.sx 2 * Spin.sy 2 + Spin.sy 2 * Spin.sx 2) +
      (p.v 6 : ℂ) • (Spin.sy 2 * Spin.sz 2 + Spin.sz 2 * Spin.sy 2) +
      (p.v 7 : ℂ) • (Spin.sz 2 * Spin.sx 2 + Spin.sx 2 * Spin.sz 2) = potential p := by
  rw [potential, Fin.sum_univ_eight, quadrupole_xx_yy, quadrupole_zz, quadrupole_xy]
  rfl

/-- A column supported on the dipoles gives the spin component used in the reference. -/
theorem column_axis (p : Parameters) (j : Fin 8)
    (h : ∀ i : Fin 8, 3 ≤ i.val → p.K i j = 0) :
    (p.K 0 j : ℂ) • Spin.sx 2 + (p.K 1 j : ℂ) • Spin.sy 2 + (p.K 2 j : ℂ) • Spin.sz 2 =
      axis (fun i => p.K i j) := by
  simp [axis, Fin.sum_univ_eight, h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide), generator]

/-- Scaling a direction preserves every operator commuting with its spin component. -/
theorem commute_scaled {P : Spin.Mat 2} {u v : Fin 8 → ℝ}
    (h : Commute P (axis u)) (t : ℝ) (hv : ∀ i, v i = t * u i) : Commute P (axis v) := by
  have he : axis v = (t : ℂ) • axis u := by
    simp only [axis, hv, Complex.ofReal_mul, mul_smul, Finset.smul_sum]
  rw [he]
  exact h.smul_right _

theorem equivalent (p : Parameters) :
    rankOneNoCommonProjector p ↔ reference p := by
  simp only [reference]
  rw [spelled_potential]
  constructor
  · rintro ⟨c, n, hc, hdip, hnorm, hK, hno⟩
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra! h
      simp [h] at hnorm
    have hz : ∀ i k : Fin 8, (3 ≤ i.val ∨ 3 ≤ k.val) → p.K i k = 0 := by
      intro i k hik
      rw [hK]
      rcases hik with hi | hk
      · rw [hdip i hi, mul_zero, zero_mul]
      · rw [hdip k hk, mul_zero]
    refine ⟨fun i k => by rw [hK, hK]; ring, hz, j,
      ⟨j, by rw [hK]; exact mul_ne_zero (mul_ne_zero hc hj) hj⟩, ?_, ?_⟩
    · intro k
      refine ⟨n k / n j, fun i => ?_⟩
      rw [hK, hK]
      field_simp
    · rintro ⟨P, hP, hPP, h0, h1, hax, hV⟩
      rw [column_axis p j (fun i hi => hz i j (.inl hi))] at hax
      refine hno ⟨P, hP, hPP, h0, h1, commute_scaled hax (c * n j)⁻¹ ?_, hV⟩
      intro i
      rw [hK]
      field_simp
  · rintro ⟨hsym, hz, j, ⟨k, hk⟩, hspan, hno⟩
    -- Symmetry forces the diagonal entry of a nonzero spanning column to be nonzero.
    have hd : p.K j j ≠ 0 := by
      obtain ⟨t, ht⟩ := hspan k
      intro he
      exact hk (by rw [hsym k j, ht j, he, mul_zero])
    let s := Real.sqrt (∑ i, p.K i j ^ 2)
    have hpos : 0 < ∑ i, p.K i j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
    have hs : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hs2 : s ^ 2 = ∑ i, p.K i j ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨s ^ 2 / p.K j j, fun i => p.K i j / s, div_ne_zero (pow_ne_zero _ hs) hd,
      fun i hi => by simp only [hz i j (.inl hi), zero_div], ?_, ?_, ?_⟩
    · simp only [div_pow]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hs2, mul_inv_cancel₀ hpos.ne']
    · intro i l
      obtain ⟨t, ht⟩ := hspan l
      beta_reduce
      rw [ht i, hsym l j, ht j]
      field_simp
    · rintro ⟨P, hP, hPP, h0, h1, hax, hV⟩
      apply hno
      rw [column_axis p j (fun i hi => hz i j (.inl hi))]
      refine ⟨P, hP, hPP, h0, h1, commute_scaled hax s ?_, hV⟩
      intro i
      field_simp

end ReviewChecks
