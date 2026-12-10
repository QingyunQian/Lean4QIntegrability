module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Regularity
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra

/-! The transfer-matrix logarithmic derivative in the normalization of the XXX model. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Lean4QIntegrability.SpinHalfNearestNeighbor

private theorem embed_swap {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Op.embed e (swap (B := Spin) 0 1) = swap (e 0) (e 1) := by
  ext s t
  rw [Op.embed_apply, swap_apply, swap_apply]
  have equiv :
      ((∀ i, (∀ a, e a ≠ i) → s i = t i) ∧ (s ∘ e) ∘ Equiv.swap 0 1 = t ∘ e) ↔
        s ∘ Equiv.swap (e 0) (e 1) = t := by
    constructor
    · rintro ⟨off, on⟩
      funext i
      by_cases inside : ∃ a, e a = i
      · obtain ⟨j, rfl⟩ := inside
        simpa [Function.comp_def, e.injective.swap_apply] using congrFun on j
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (Ne.symm (not_exists.mp inside 0)) (Ne.symm (not_exists.mp inside 1))]
        exact off i (not_exists.mp inside)
    · intro eq
      refine ⟨fun i hi => ?_, funext fun j => ?_⟩
      · simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm (hi 0)) (Ne.symm (hi 1))] using congrFun eq i
      · simpa [Function.comp_def, e.injective.swap_apply] using congrFun eq (e j)
  split_ifs <;> tauto

private theorem isotropic_density (p : Parameters) (J : ℝ) (hJ : p.J = J • 1) :
    bondDensity p = (J : ℂ) • ((2 : ℕ) • swap (B := Spin) (0 : Fin 2) 1 - 1) := by
  have pair (a : Pauli) : (![a, a] : Fin 2 → Pauli) = fun _ => a := by
    funext i
    fin_cases i <;> rfl
  rw [← pauli_bond_eq_swap]
  simp [bondDensity, hJ, Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, axis, pair,
    smul_add]

private theorem forward_swap_sum (N : ℕ) :
    (∑ j : Fin N, swap (B := Spin) j (finRotate N j)) = nearestSwapSum N := by
  unfold nearestSwapSum
  simpa only [Equiv.symm_apply_apply] using
    Equiv.sum_comp (finRotate N) (fun j => swap (B := Spin) ((finRotate N).symm j) j)

/-- With scalar exchange J and zero field, the model's Pauli normalization gives
H = J (2 T′(0) T(0)⁻¹ − N I). This includes both oriented bonds at N = 2. -/
theorem hamiltonian_eq_logarithmic_derivative {N : ℕ} (hN : 2 ≤ N) (p : Parameters)
    (J : ℝ) (hJ : p.J = J • 1) (hb : p.b = 0) :
    hamiltonian .periodic p N =
      (J : ℂ) • ((2 : ℕ) • (deriv (transfer N) 0 * (transfer N 0)⁻¹) - N • 1) := by
  rw [logarithmic_derivative_zero N hN]
  have offset (j : Fin N) : Chain.offset j 1 = finRotate N j := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    rw [finRotate_apply]
    apply Fin.ext
    simp [Fin.add_def, Chain.offset]
  simp only [hamiltonian, hN, ↓reduceDIte, hb, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
    Finset.sum_const_zero, add_zero, isotropic_density p J hJ, Chain.translationSum,
    Boundary.starts,
    Op.embed_smul, Op.embed_sub, Op.embed_one, two_nsmul, Op.embed_add, embed_swap, Chain.shift_apply,
    Fin.val_zero, Fin.val_one, Chain.offset_zero, offset, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, forward_swap_sum]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
