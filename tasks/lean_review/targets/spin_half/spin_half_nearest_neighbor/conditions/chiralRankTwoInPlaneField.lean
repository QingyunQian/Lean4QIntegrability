import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∃ i j : Fin 3, p.J i j ≠ p.J j i) ∧ (∃ v : Fin 3 → ℝ, (∃ k : Fin 3, v k ≠ 0) ∧ (∀ w : Fin 3 → ℝ, ((∀ i : Fin 3, p.J i 0 * w 0 + p.J i 1 * w 1 + p.J i 2 * w 2 = 0) ↔ (∃ c : ℝ, ∀ k : Fin 3, w k = c * v k)) ∧ ((∀ i : Fin 3, p.J 0 i * w 0 + p.J 1 i * w 1 + p.J 2 i * w 2 = 0) ↔ (∃ c : ℝ, ∀ k : Fin 3, w k = c * v k)))) ∧ (∃ i : Fin 3, p.J i 0 * p.b 0 + p.J i 1 * p.b 1 + p.J i 2 * p.b 2 ≠ 0)

private theorem kernel_line (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.rank = 2 ↔ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
      ∀ w, A.mulVec w = 0 ↔ ∃ c : ℝ, w = c • v := by
  let K := LinearMap.ker A.mulVecLin
  have rankNull : A.rank + Module.finrank ℝ K = 3 := by
    simpa [Matrix.rank, K] using A.mulVecLin.finrank_range_add_finrank_ker
  have one : A.rank = 2 ↔ Module.finrank ℝ K = 1 := by omega
  rw [one, finrank_eq_one_iff']
  constructor
  · rintro ⟨v, hv, span⟩
    refine ⟨v.val, fun z => hv (Subtype.ext z), fun w => ⟨fun hz => ?_, ?_⟩⟩
    · obtain ⟨c, hc⟩ := span ⟨w, hz⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    · rintro ⟨c, rfl⟩
      exact K.smul_mem c v.property
  · rintro ⟨v, hv, span⟩
    have mem : v ∈ K := (span v).mpr ⟨1, (one_smul _ v).symm⟩
    refine ⟨⟨v,mem⟩, fun h => hv (congrArg Subtype.val h), fun w => ?_⟩
    obtain ⟨c,hc⟩ := (span _).mp w.property
    exact ⟨c, Subtype.ext hc.symm⟩

theorem equivalent (p : Parameters) :
    chiralRankTwoInPlaneField p ↔ reference p := by
  unfold chiralRankTwoInPlaneField nonsymmetricExchange symmetricExchange reference
  have rows (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
      A.mulVec v = 0 ↔ ∀ i, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 = 0 := by
    simp [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have skew : (¬ p.J.IsSymm) ↔ ∃ i j, p.J i j ≠ p.J j i := by
    rw [symmetric_iff_entries]; push Not; rfl
  have necoord (v : Fin 3 → ℝ) : v ≠ 0 ↔ ∃ k, v k ≠ 0 := by simp [funext_iff]
  have multiples (w v : Fin 3 → ℝ) :
      (∃ c : ℝ, w = c • v) ↔ ∃ c : ℝ, ∀ k, w k = c * v k := by simp [funext_iff]
  have fld := not_congr (rows p.J p.b)
  push Not at fld
  rw [skew, kernel_line, fld]
  constructor
  · rintro ⟨ns, ⟨v,hv,span⟩, common, field⟩
    refine ⟨ns, ⟨v, (necoord v).mp hv, fun w => ?_⟩, field⟩
    exact ⟨(rows p.J w).symm.trans ((span w).trans (multiples w v)),
      (rows p.J.transpose w).symm.trans ((common w).symm.trans ((span w).trans (multiples w v)))⟩
  · rintro ⟨ns, ⟨v,hv,span⟩, field⟩
    refine ⟨ns, ⟨v,(necoord v).mpr hv, fun w => ?_⟩, fun w => ?_, field⟩
    · exact (rows p.J w).trans ((span w).1.trans (multiples w v).symm)
    · exact (rows p.J w).trans ((span w).1.trans ((span w).2.symm.trans (rows p.J.transpose w).symm))

end ReviewChecks
