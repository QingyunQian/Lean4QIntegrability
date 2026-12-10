module

public import Lean4QIntegrability.Core.Lattice.Operator
public import Lean4QIntegrability.Core.Spin.Pauli
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

variable {B ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B]

/-- Permute the sites of a product basis. A row indexed by s has its 1 in column s ∘ σ. -/
def sitePermutation (σ : Equiv.Perm ι) : Op B ι :=
  Equiv.Perm.permMatrix ℂ (σ.symm.arrowCongr (Equiv.refl B))

/-- Exchange two tensor factors, leaving every other factor fixed. -/
def swap (a b : ι) : Op B ι := sitePermutation (Equiv.swap a b)

theorem swap_apply (a b : ι) (s t : ι → B) :
    swap a b s t = if s ∘ Equiv.swap a b = t then 1 else 0 := by
  simp [swap, sitePermutation, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.arrowCongr]

/-- Yang's unnormalized rational R-matrix with spectral parameter u. -/
def rMatrix (a b : ι) (u : ℂ) : Op B ι :=
  u • 1 + swap a b

variable [Fintype B]

theorem sitePermutation_mul (σ τ : Equiv.Perm ι) :
    sitePermutation (B := B) (σ * τ) = sitePermutation σ * sitePermutation τ := by
  unfold sitePermutation
  rw [← Matrix.permMatrix_mul]
  congr 1

theorem swap_mul_self (a b : ι) : swap (B := B) a b * swap a b = 1 := by
  rw [swap, ← sitePermutation_mul, Equiv.swap_mul_self]
  exact Matrix.permMatrix_one (n := ι → B) (R := ℂ)

private theorem swap_transport (a b c d : ι) :
    swap (B := B) a b * swap c d =
      swap (Equiv.swap a b c) (Equiv.swap a b d) * swap a b := by
  simp only [swap, ← sitePermutation_mul, Equiv.mul_swap_eq_swap_mul (Equiv.swap a b) c d]

/-- R-matrices supported on disjoint site pairs commute. -/
theorem rMatrix_commute_of_disjoint (a b c d : ι)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (u v : ℂ) :
    Commute (rMatrix (B := B) a b u) (rMatrix c d v) := by
  have swaps := swap_transport (B := B) a b c d
  rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne hda hdb] at swaps
  unfold Commute SemiconjBy rMatrix
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [swaps]
  module

/-- Two opposite spectral parameters give a scalar multiple of the identity. -/
theorem rMatrix_mul_neg (a b : ι) (u : ℂ) :
    rMatrix (B := B) a b u * rMatrix a b (-u) = (1 - u ^ 2) • 1 := by
  simp only [rMatrix, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    swap_mul_self]
  module

/-- The difference-form Yang–Baxter equation on three distinct tensor factors. -/
theorem yangBaxter (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u v : ℂ) :
    rMatrix (B := B) a b (u - v) * rMatrix a c u * rMatrix b c v =
      rMatrix b c v * rMatrix a c u * rMatrix a b (u - v) := by
  let X := swap (B := B) a b
  let Y := swap (B := B) a c
  let Z := swap (B := B) b c
  have xy : X * Y = Z * X := by
    simpa [X, Y, Z, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] using
      swap_transport (B := B) a b a c
  have yz : Y * Z = Z * X := by
    rw [← xy]
    simpa [X, Y, Z, Equiv.swap_apply_of_ne_of_ne hab.symm hbc, swap, Equiv.swap_comm b a] using
      swap_transport (B := B) a c b c
  have yx : Y * X = X * Z := by
    symm
    simpa [X, Y, Z, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] using
      swap_transport (B := B) a b b c
  have zy : Z * Y = X * Z := by
    simpa [X, Y, Z, Equiv.swap_apply_of_ne_of_ne hab hac] using
      swap_transport (B := B) b c a c
  have triple : X * Y * Z = Z * Y * X := by
    rw [xy, mul_assoc Z X, mul_assoc Z Y, yx]
  change ((u - v) • 1 + X) * (u • 1 + Y) * (v • 1 + Z) =
    (v • 1 + Z) * (u • 1 + Y) * ((u - v) • 1 + X)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [triple, xy, yz, yx, zy]
  module

/-- In the spin-half representation, the isotropic XXX bond is twice the swap minus identity. -/
theorem pauli_bond_eq_swap :
    PauliString.toOp (fun _ : Fin 2 => Pauli.X) + PauliString.toOp (fun _ => Pauli.Y) +
      PauliString.toOp (fun _ => Pauli.Z) = (2 : ℕ) • swap 0 1 - 1 := by
  rw [two_nsmul]
  ext s t
  have coordinates (x : Fin 2 → Fin 2) : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨s₀, s₁, rfl⟩ : ∃ a b, s = ![a, b] := ⟨_, _, coordinates s⟩
  obtain ⟨t₀, t₁, rfl⟩ : ∃ a b, t = ![a, b] := ⟨_, _, coordinates t⟩
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases t₀ <;> fin_cases t₁ <;>
    norm_num [PauliString.toOp, Pauli.matrix, Fin.prod_univ_two, swap_apply, funext_iff,
      Fin.forall_fin_succ, Function.comp_def, Equiv.swap_apply_def, Matrix.one_apply,
      Matrix.sub_apply, Matrix.add_apply, Complex.I_mul_I]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
