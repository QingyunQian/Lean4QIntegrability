module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Entries
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Hecke
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.PerkSchultz
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.TemperleyLieb
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two Temperley–Lieb families and the Perk–Schultz model use the same
double commutator. Only the two-site identification is parameter-dependent. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor

private theorem one_entry (x y : Fin 2 → Fin 3) :
    (1 : Bond) x y = if x 0 = y 0 ∧ x 1 = y 1 then 1 else 0 := by
  rw [Matrix.one_apply]
  have eq : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h, h'⟩
      funext i
      fin_cases i
      · exact h
      · exact h'
  simp only [eq]

private theorem zero_field : diagonalField 0 0 = 0 := by
  funext i
  fin_cases i <;> rfl

/-- Both signs of hyc2 and the q-deformation have the same singlet vector
with opposite-pair weights q, −s and 1/q. -/
private theorem singlet_rel (q s : ℂ) (hq : q ≠ 0) (hs : s * s = 1) :
    Hecke (singlet ![q, -s, q⁻¹]) (∑ i, (![q, -s, q⁻¹] i) ^ 2) := by
  apply singlet_hecke
  intro i
  fin_cases i
  · exact mul_inv_cancel₀ hq
  · exact (neg_mul_neg s s).trans hs
  · exact inv_mul_cancel₀ hq

private theorem hyc_bond {p : Parameters} {t s : ℝ} (hs : isSign s)
    (h : scaledAxial p t (-1 / 2) (-s / 2) (1 / 6) (s / 2) 1 0) :
    gauged p 0 = (t : ℂ) •
      (singlet ![1, -(s : ℂ), (1 : ℂ)⁻¹] - (1 / 3 : ℂ) • (1 : Bond)) := by
  obtain ⟨hK, h4, hv⟩ := h
  have hk : p.K = orientedBlocks (t * (-s / 2)) (t * (s / 2)) 0 (t * (-1 / 2))
      (t / 2) 0 (t * (1 / 6)) := by
    rw [hK]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axialExchange, orientedBlocks, realBlocks]
  have hzero : p.v = diagonalField 0 0 := by
    rw [zero_field]
    funext i
    by_cases hi : i = 4
    · subst i
      simpa using h4
    · exact hv i hi
  ext x y
  rw [gauged_entries hk hzero, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    one_entry, singlet, Matrix.of_apply]
  generalize x 0 = i, x 1 = j, y 0 = k, y 1 = m
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    norm_num [blockEntries, Fin.rev, smul_eq_mul, hs2] <;> ring_nf
  simp [hs2]
  ring

public theorem periodicHyc2 :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.hyc2 where
  nonempty := by
    refine ⟨⟨axialExchange (1 * (-1 / 2)) (1 * (-1 / 2)) (1 * (1 / 6))
      (1 * (1 / 2)) (1 * 1), 0⟩, 1, 1, one_ne_zero, Or.inl rfl, rfl, ?_, fun _ _ => rfl⟩
    exact (mul_zero _).symm
  applicable p _ := applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨t, s, _, hs, h⟩ := hp
    have hs2 : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    exact satisfies_of_hecke 0 t (1 / 3) (by simpa using hyc_bond hs h)
      (singlet_rel 1 s one_ne_zero hs2)

/-- A gradient removes the asymmetry between the two end fields. -/
private theorem tl_satisfies (p : Parameters) (hp : tlQ p) :
    ReshetikhinCondition.criterion.property (periodic.family p) := by
  obtain ⟨l, q, _, hq, hk, hv⟩ := hp
  have ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  refine satisfies_of_hecke (l * (q ^ 2 - 1 / q ^ 2) / 6) l
    (((q : ℂ) ^ 2 + 1 + (q : ℂ)⁻¹ ^ 2) / 9) ?_ (singlet_rel q 1 ne (one_mul _))
  ext x y
  rw [gauged_entries hk hv, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    one_entry, singlet, Matrix.of_apply]
  generalize x 0 = i, x 1 = j, y 0 = k, y 1 = m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    norm_num [blockEntries, Fin.rev, smul_eq_mul, ne, one_div] <;> ring

public theorem periodicTlQ :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.tlQ where
  nonempty := by
    refine ⟨⟨orientedBlocks (-(1 : ℝ) * (1 + 1 / 1) / 4) (-(-1 * (1 + 1 / 1) / 4))
      (1 * (1 - 1 / 1) / 4) (-1 * (1 ^ 2 + 1 / 1 ^ 2) / 4) (1 / 2)
      (1 * (1 ^ 2 - 1 / 1 ^ 2) / 12) (1 * (1 ^ 2 + 1 / 1 ^ 2 + 4) / 36),
      diagonalField 0 (1 * (1 ^ 2 + 1 / 1 ^ 2 - 2) / 9)⟩, 1, 1, one_ne_zero, zero_lt_one,
        rfl, rfl⟩
  applicable p _ := applicable p
  satisfies p hp := tl_satisfies p hp

private theorem perk_satisfies (p : Parameters) (hp : perkSchultz p) :
    ReshetikhinCondition.criterion.property (periodic.family p) := by
  obtain ⟨l, q, hlq, hk, hv⟩ := hp
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hlq
  refine satisfies_of_hecke (l * (q - 1 / q) / 3) l
    (((q : ℂ) + (q : ℂ)⁻¹) / 3) ?_ (perk_hecke q hq)
  ext x y
  rw [gauged_entries hk (hv.trans zero_field.symm), Matrix.smul_apply, Matrix.sub_apply,
    Matrix.smul_apply, one_entry, perK, Matrix.of_apply]
  generalize x 0 = i, x 1 = j, y 0 = k, y 1 = m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    norm_num [blockEntries, smul_eq_mul, one_div] <;> ring

public theorem periodicPerkSchultz :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.perkSchultz where
  nonempty := by
    refine ⟨⟨orientedBlocks (-1 / 2) (-1 / 2) 0 (-1 * (1 + 1 / 1) / 4) (-1 / 2)
      (1 * (1 / 1 - 1) / 12) (-1 * (1 + 1 / 1) / 12), 0⟩, 1, 1, by norm_num, rfl, rfl⟩
  applicable p _ := applicable p
  satisfies p hp := perk_satisfies p hp

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
