module

public import Lean4QIntegrability.Core.Quasilocal.Charges
import Mathlib.Algebra.BigOperators.Fin

/-! # The zero-extra-charge case of the quasilocal hierarchy -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

namespace Physical

variable {ι : Type*} [Fintype ι]

theorem normalizedTrace_smul (z : ℂ) (A : Matrix ι ι ℂ) :
    normalizedTrace (z • A) = z * normalizedTrace A := by
  rw [normalizedTrace, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, normalizedTrace]

theorem centered_smul [DecidableEq ι] (z : ℂ) (A : Matrix ι ι ℂ) :
    centered (z • A) = z • centered A := by
  rw [centered, normalizedTrace_smul, centered, smul_sub, mul_smul]

end Physical

namespace PhysicalChainFamily

variable {b : Boundary} {H : PhysicalChainFamily b} {A : H.OperatorFamily}

/-- Real scaling multiplies the centered variance by the square of the
scale. This equality is valid before any limit along allowed sizes. -/
theorem variancePerSite_real_smul (H : PhysicalChainFamily b) (c : ℝ)
    (A : H.OperatorFamily) (L : H.sizes) :
    H.variancePerSite (fun n hn => (c : ℂ) • A n hn) L = c ^ 2 * H.variancePerSite A L := by
  rw [variancePerSite, Physical.centered_smul, smul_pow, Physical.normalizedTrace_smul,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_div_assoc, variancePerSite]

theorem PositiveVariance.real_smul (h : H.PositiveVariance A) {c : ℝ} (hc : c ≠ 0) :
    H.PositiveVariance (fun n hn => (c : ℂ) • A n hn) := by
  obtain ⟨v, hv, hlim⟩ := h
  refine ⟨c ^ 2 * v, mul_pos (sq_pos_of_ne_zero hc) hv, ?_⟩
  exact (hlim.const_mul _).congr (fun L => (H.variancePerSite_real_smul c A L).symm)

section Periodic

variable {F : PhysicalChainFamily .periodic} {n : ℕ}

/-- In one dimension, strict positivity in every real direction is
equivalent to strict positivity for the single generating family. -/
theorem independent_one_iff (F : PhysicalChainFamily .periodic) (Q : Fin 1 → F.OperatorFamily) :
    F.Independent Q ↔ F.PositiveVariance (Q 0) := by
  refine ⟨fun h => h.positiveVariance 0, ?_⟩
  intro h v hv
  have nz : v 0 ≠ 0 := by
    intro h0
    apply hv
    funext i
    rw [Subsingleton.elim i 0]
    exact h0
  have eq : F.realCombination Q v = fun L hL => (v 0 : ℂ) • Q 0 L hL := by
    funext L hL
    simp [realCombination]
  rw [eq]
  exact h.real_smul nz

theorem Charges.hermitian (h : F.Charges n) :
    ∀ L hL, (F.hamiltonian L hL).IsHermitian := by
  obtain ⟨Q, _, herm, first, _⟩ := h
  rw [← first]
  exact herm 0

/-- The Hamiltonian alone supplies zero additional directions. -/
theorem Charges.of_energy (herm : ∀ L hL, (F.hamiltonian L hL).IsHermitian)
    (ql : F.QL F.hamiltonian) (var : F.PositiveVariance F.hamiltonian) : F.Charges 0 := by
  refine ⟨fun _ => F.hamiltonian, 0, fun _ => herm, rfl, fun _ => ql,
    fun _ _ _ _ _ => Commute.refl _, ?_⟩
  exact (F.independent_one_iff _).mpr var

theorem charges_zero_iff (F : PhysicalChainFamily .periodic) :
    F.Charges 0 ↔ (∀ L hL, (F.hamiltonian L hL).IsHermitian) ∧
      F.QL F.hamiltonian ∧ F.PositiveVariance F.hamiltonian :=
  ⟨fun h => ⟨h.hermitian, h.energy⟩, fun h => Charges.of_energy h.1 h.2.1 h.2.2⟩

end Periodic
end PhysicalChainFamily

end
end Lean4QIntegrability
