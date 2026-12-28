module

public import Lean4QIntegrability.Tasks.XXZ.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin.OpenAxisHierarchy
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases

/-! Open free-end commuting local conserved quantity hierarchy for the zero-field XXZ chain
(`XXZ.zeroField`) for every real anisotropy `Δ`. At zero field, `XXZ.openFree.family p`
coincides identically at every length `N ≥ 1` with
`SpinHalfNearestNeighbor.openFree.family ⟨Matrix.diagonal ![1, 1, p.Δ], 0⟩`,
so the open double-row Sklyanin engine gives mutually commuting Hermitian charges of
exact ranges `4, 6, 8, ...` for all `N ≥ 2 * (2 * a + 2)`. -/

namespace Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy

open Lean4QIntegrability.XXZ
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin

private noncomputable def xxzAxisParam (Δ : ℝ) : SpinHalfNearestNeighbor.Parameters :=
  ⟨Matrix.diagonal ![1, 1, Δ], 0⟩

private theorem zeroField_hamiltonian_eq {p : XXZ.Parameters} (hp : XXZ.zeroField p) (N : ℕ) :
    XXZ.hamiltonian .openFree p N =
      SpinHalfNearestNeighbor.hamiltonian .openFree (xxzAxisParam p.Δ) N := by
  have hzero : ∀ n j, p.h n j = 0 := hp
  have hzero_b : (xxzAxisParam p.Δ).b = 0 := rfl
  unfold XXZ.hamiltonian SpinHalfNearestNeighbor.hamiltonian
  simp only [hzero, hzero_b, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
    Pi.zero_apply]
  by_cases h2 : 2 ≤ N
  · rw [dite_eq_left h2, Chain.translationSum, Chain.productSum, Chain.productSum,
      Chain.productSum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbond : SpinHalfNearestNeighbor.bondDensity (xxzAxisParam p.Δ) =
        NoHigherLocalCharges.ZeroField.bondPair .X +
        NoHigherLocalCharges.ZeroField.bondPair .Y +
        (p.Δ : ℂ) • NoHigherLocalCharges.ZeroField.bondPair .Z := by
      have hv0 : (![(1 : ℝ), 1, p.Δ] : Fin 3 → ℝ) 0 = 1 := rfl
      have hv1 : (![(1 : ℝ), 1, p.Δ] : Fin 3 → ℝ) 1 = 1 := rfl
      have hv2 : (![(1 : ℝ), 1, p.Δ] : Fin 3 → ℝ) 2 = p.Δ := rfl
      simp only [SpinHalfNearestNeighbor.bondDensity, xxzAxisParam, Fin.sum_univ_three,
        Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, hv0, hv1, hv2,
        Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, add_zero, zero_add,
        SpinHalfNearestNeighbor.axis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        NoHigherLocalCharges.ZeroField.bondPair, PauliWord.matrix]
      have hpair (a : Pauli) : (![a, a] : Fin 2 → Pauli) = fun _ => a := by
        funext i; fin_cases i <;> rfl
      change PauliString.toOp ![Pauli.X, Pauli.X] + PauliString.toOp ![Pauli.Y, Pauli.Y] +
        (p.Δ : ℂ) • PauliString.toOp ![Pauli.Z, Pauli.Z] = _
      rw [hpair .X, hpair .Y, hpair .Z]
    rw [hbond, Op.embed_add, Op.embed_add, Op.embed_smul,
      NoHigherLocalCharges.ZeroField.embed_bondPair h2 j .X,
      NoHigherLocalCharges.ZeroField.embed_bondPair h2 j .Y,
      NoHigherLocalCharges.ZeroField.embed_bondPair h2 j .Z]
  · rw [dite_eq_right h2]
    have hempty : Boundary.starts .openFree N 2 = ∅ := by
      ext j
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    simp [Chain.productSum, hempty]

private theorem zeroField_family_eq {p : XXZ.Parameters} (hp : XXZ.zeroField p) :
    XXZ.openFree.family p = SpinHalfNearestNeighbor.openFree.family (xxzAxisParam p.Δ) := by
  cases p
  dsimp only [XXZ.openFree, XXZ.family, SpinHalfNearestNeighbor.openFree,
    SpinHalfNearestNeighbor.family, SpinHalfNearestNeighbor.minimumSize]
  congr 1
  funext N hN
  exact zeroField_hamiltonian_eq hp N

/-- Open free-end zero-field XXZ chains satisfy `LocalConservedQuantityHierarchy`
for every real anisotropy `Δ`. -/
public theorem openFreeZeroField :
    Tasks.XXZ.LocalConservedQuantityHierarchy.openFree.zeroField where
  nonempty := ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl⟩
  applicable p _ :=
    ⟨le_rfl, fun m => ⟨max 1 m, le_max_left 1 m, le_max_right 1 m⟩,
      fun N _ => XXZ.hamiltonian_isHermitian .openFree p N,
      2, 0, fun N _ _ => XXZ.hamiltonian_mem_rangeLE .openFree p N⟩
  satisfies p hp := by
    rw [zeroField_family_eq hp]
    exact openDiag_satisfies (xxzAxisParam p.Δ) 1 1 p.Δ 0 rfl
      (by funext i; fin_cases i <;> rfl) one_ne_zero one_ne_zero (by norm_num) (Or.inl rfl)

end Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy
