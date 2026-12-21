module

public import Lean4QIntegrability.Tasks.Specializations.XXZ
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases

/-! Specializations between subdomains of the XXZ chain, and from the zero-field open XXZ chain
into the uniform nearest-neighbor spin-1/2 chain. -/

namespace Lean4QIntegrability.Results.XXZ.Specializations

open Lean4QIntegrability.XXZ
open Lean4QIntegrability.SpinHalfNearestNeighbor (axis bondDensity)

/-- The periodic XX chain is the zero-field easy-plane XXZ chain at `γ = π / 2`. -/
public theorem periodicXXToZeroFieldEasyPlane :
    Tasks.Specializations.XXZ.periodic.xx_to_XXZ_zeroFieldEasyPlane :=
  Model.Specializes.of_subset
    ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
    fun _ => xx_zeroFieldEasyPlane

/-- On a ring, the zero-field easy-plane XXZ chain is the zero-field XXZ chain at the
anisotropies `Δ = cos γ` with `0 < γ < π`. The subdomain contains the XX chain, at
`γ = π / 2`. -/
public theorem periodicZeroFieldEasyPlaneToZeroField :
    Tasks.Specializations.XXZ.periodic.zeroFieldEasyPlane_to_XXZ_zeroField :=
  Model.Specializes.of_subset
    ⟨⟨0, fun _ _ => 0⟩, xx_zeroFieldEasyPlane ⟨fun _ _ => rfl, rfl⟩⟩
    fun _ => zeroFieldEasyPlane_zeroField

private theorem embed_pair_eq_productAt {N : ℕ} (h : 2 ≤ N) (j : Fin N) (a : Pauli) :
    Op.embed (Chain.shift j h) (PauliString.toOp ![a, a]) =
      Chain.productAt ![a.matrix, a.matrix] j := by
  have heq : PauliString.toOp ![a, a] = NoHigherLocalCharges.ZeroField.bondPair a := by
    change PauliString.toOp ![a, a] = PauliString.toOp (fun _ : Fin 2 => a)
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [heq]
  exact NoHigherLocalCharges.ZeroField.embed_bondPair h j a

private theorem openFree_hamiltonian_eq {p : Parameters} (hp : zeroField p) (N : ℕ) :
    XXZ.hamiltonian .openFree p N =
      SpinHalfNearestNeighbor.hamiltonian .openFree (toSpinHalfNearestNeighbor p) N := by
  have hfield : ∀ k : Fin N, p.h N k = 0 := hp N
  simp only [XXZ.hamiltonian, SpinHalfNearestNeighbor.hamiltonian, toSpinHalfNearestNeighbor,
    hfield, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero, Pi.zero_apply]
  by_cases h : 2 ≤ N
  · simp only [h, ↓reduceDIte, bondDensity, axis, Fin.sum_univ_three, Matrix.diagonal_apply,
      Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul,
      add_zero, zero_add, Chain.translationSum, Op.embed_add, Op.embed_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, embed_pair_eq_productAt h, Chain.productSum]
    rfl
  · simp only [h, ↓reduceDIte]
    have hempty : Boundary.openFree.starts N 2 = ∅ := by
      ext j
      simp [Boundary.starts]
      omega
    simp [Chain.productSum, hempty]

private theorem openFree_family_eq {p : Parameters} (hp : zeroField p) :
    XXZ.openFree.family p =
      SpinHalfNearestNeighbor.openFree.family (toSpinHalfNearestNeighbor p) := by
  have hfun : (fun N (_ : 1 ≤ N) => XXZ.hamiltonian .openFree p N) =
      (fun N (_ : 1 ≤ N) =>
        SpinHalfNearestNeighbor.hamiltonian .openFree (toSpinHalfNearestNeighbor p) N) := by
    funext N _
    exact openFree_hamiltonian_eq hp N
  change (⟨2, {N | 1 ≤ N}, _, _⟩ : ChainFamily .openFree) = ⟨2, {N | 1 ≤ N}, _, _⟩
  congr 1

/-- On the open chain with free ends, the zero-field isotropic XXZ chain specializes the
isotropic subdomain of the uniform nearest-neighbor spin-1/2 chain via `J = I`, `b = 0`. -/
public theorem openFreeXXXToSpinHalfXXX :
    Tasks.Specializations.XXZ.openFree.xxx_to_SpinHalfNearestNeighbor_xxx where
  nonempty := ⟨⟨1, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
  maps p hp := by
    have hJ : (toSpinHalfNearestNeighbor p).J = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toSpinHalfNearestNeighbor, hp.2]
    exact (SpinHalfNearestNeighbor.full_rank_scalar_iff
      (p := toSpinHalfNearestNeighbor p)).mpr ⟨1, one_ne_zero, hJ⟩
  family p hp := openFree_family_eq hp.1

/-- On the open chain with free ends, the zero-field XXZ chain specializes the symmetric-exchange
subdomain of the uniform nearest-neighbor spin-1/2 chain via `J = diag(1, 1, Δ)`, `b = 0`. -/
public theorem openFreeZeroFieldToSpinHalfSymmetricExchange :
    Tasks.Specializations.XXZ.openFree.zeroField_to_SpinHalfNearestNeighbor_symmetricExchange where
  nonempty := ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl⟩
  maps p _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toSpinHalfNearestNeighbor]
  family p hp := openFree_family_eq hp

end Lean4QIntegrability.Results.XXZ.Specializations
