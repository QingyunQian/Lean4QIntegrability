module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame

/-! Principal axes for the symmetric rank-two exchange with a field in its kernel. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
open Matrix

/-- Choose a null eigenvector and a nonzero-eigenvalue eigenvector from the same
orthonormal basis. This also applies when the two nonzero eigenvalues coincide. -/
private theorem principal_pair {p : Parameters} (hp : xyNormalField p) :
    ∃ (x z : Fin 3 → ℝ) (jz : ℝ), x ⬝ᵥ x = 1 ∧ z ⬝ᵥ z = 1 ∧ z ⬝ᵥ x = 0 ∧
      p.J.mulVec x = 0 ∧ p.J.mulVec z = jz • z ∧ jz ≠ 0 := by
  have rank := hp.2.1
  let herm : p.J.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hp.1
  have det : p.J.det = 0 := by
    by_contra hn
    have := rank_three_iff_det_ne_zero.mpr hn
    omega
  obtain ⟨i, hi⟩ : ∃ i, herm.eigenvalues i = 0 := by
    rw [herm.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at det
    simpa using det
  obtain ⟨j, hj⟩ : ∃ j, herm.eigenvalues j ≠ 0 := by
    by_contra! h
    have r := herm.rank_eq_rank_diagonal
    rw [show herm.eigenvalues = 0 from funext h] at r
    simp at r
    omega
  let U := herm.eigenvectorUnitary
  have dots (a b : Fin 3) : U.val.col a ⬝ᵥ U.val.col b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    have e := congrFun (congrFun (Unitary.coe_star_mul_self U) a) b
    simpa [dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Unitary.coe_star, Matrix.col] using e
  have ji : j ≠ i := fun e => hj (e ▸ hi)
  refine ⟨U.val.col i, U.val.col j, herm.eigenvalues j, by simpa using dots i i,
    by simpa using dots j j, by simpa [ji] using dots j i, ?_, ?_, hj⟩
  · simpa [U, hi] using herm.mulVec_eigenvectorBasis i
  · simpa [U] using herm.mulVec_eigenvectorBasis j

/-- In a right-handed frame with the null axis first, the exchange is diagonal and the
field is parallel to the first axis (possibly zero). -/
private theorem real_principal_frame {p : Parameters} (hp : xyNormalField p) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (jy jz g : ℝ), O.transpose * O = 1 ∧
      O.col 1 = crossProduct (O.col 2) (O.col 0) ∧
      O.transpose * p.J * O = Matrix.diagonal ![0, jy, jz] ∧
      O.transpose.mulVec p.b = ![g, 0, 0] := by
  obtain ⟨x, z, jz, xx, zz, zx, jx, jze, jnz⟩ := principal_pair hp
  let y := crossProduct z x
  have xz : x ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
  have zy : z ⬝ᵥ y = 0 := dot_self_cross _ _
  have xy : x ⬝ᵥ y = 0 := dot_cross_self _ _
  have yz : y ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
  have yx : y ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have yy : y ⬝ᵥ y = 1 := by simp [y, cross_dot_cross, zz, xx, zx, xz]
  let rows : Matrix (Fin 3) (Fin 3) ℝ := ![x, y, z]
  let O := rows.transpose
  have orth : O.transpose * O = 1 := by
    ext a b
    change dotProduct (rows a) (rows b) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
    fin_cases a <;> fin_cases b <;> simp [rows, xx, xy, xz, yx, yy, yz, zx, zy, zz]
  let A := O.transpose * p.J * O
  let jy := A 1 1
  have entry (i j : Fin 3) : A i j = O.col i ⬝ᵥ p.J.mulVec (O.col j) := by
    dsimp only [A]
    rw [Matrix.mul_assoc]
    rfl
  have c₀ (i : Fin 3) : A i 0 = 0 := by
    rw [entry, show O.col 0 = x from rfl, jx, dotProduct_zero]
  have c₂ (i : Fin 3) : A i 2 = jz * (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
    rw [entry, show O.col 2 = z from rfl, jze, dotProduct_smul]
    have dots := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i 2) orth
    exact congrArg (jz * ·) dots
  have sym : A.IsSymm := by
    change (O.transpose * p.J * O).transpose = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hp.1, ← Matrix.mul_assoc]
    rfl
  have r₀ : A 0 1 = 0 := (sym.apply 1 0).trans (c₀ 1)
  have r₂ : A 2 1 = 0 := (sym.apply 1 2).trans (by simp [c₂])
  have diag : A = Matrix.diagonal ![0, jy, jz] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, c₀, c₂, jy, r₀, r₂]
  have jy_ne : jy ≠ 0 := by
    intro hy
    have det : O.det ≠ 0 := by
      intro hd
      have e := congrArg Matrix.det orth
      simp [Matrix.det_mul, hd] at e
    have rankA : A.rank = 2 := by
      rw [show A = O.transpose * p.J * O from rfl, Matrix.rank_mul_eq_left_of_det_ne_zero O _ det,
        Matrix.rank_mul_eq_right_of_det_ne_zero O.transpose _ (by simpa using det), hp.2.1]
    rw [diag, hy, Matrix.rank_diagonal] at rankA
    have support : Finset.univ.filter (fun i : Fin 3 => ![(0 : ℝ), 0, jz] i ≠ 0) = {2} := by
      ext i
      fin_cases i <;> simp [jnz]
    simp [Fintype.card_subtype, support] at rankA
  let b := O.transpose.mulVec p.b
  have kernel : A.mulVec b = 0 := by
    have back : O.mulVec b = p.b := by
      rw [show b = O.transpose.mulVec p.b from rfl, Matrix.mulVec_mulVec, mul_eq_one_comm.mp orth, Matrix.one_mulVec]
    rw [show A = O.transpose * p.J * O from rfl, ← Matrix.mulVec_mulVec, back, ← Matrix.mulVec_mulVec, hp.2.2, Matrix.mulVec_zero]
  rw [diag] at kernel
  have v₁ := congrFun kernel 1
  have v₂ := congrFun kernel 2
  simp [Matrix.mulVec_diagonal, jy_ne] at v₁
  simp [Matrix.mulVec_diagonal, jnz] at v₂
  refine ⟨O, jy, jz, b 0, orth, rfl, diag, ?_⟩
  change b = _
  funext i
  fin_cases i <;> simp [v₁, v₂]

/-- A single change of basis rotates the three Hermitian spin axes and the full periodic
Hamiltonian simultaneously. The field amplitude can vanish and the planar couplings may
be equal. -/
theorem exists_normal_frame {p : Parameters} (hp : xyNormalField p) :
    ∃ (S T P R U : Matrix (Fin 2) (Fin 2) ℂ) (jz jy g : ℝ), S * T = 1 ∧
      P.IsHermitian ∧ R.IsHermitian ∧ U.IsHermitian ∧ S * P * T = Pauli.Z.matrix ∧
      S * R * T = Pauli.X.matrix ∧ S * U * T = Pauli.Y.matrix ∧
      ∀ N, 2 ≤ N → conj S T (hamiltonian .periodic p N) =
        hamiltonian .periodic ⟨Matrix.diagonal ![0, jy, jz], ![g, 0, 0]⟩ N := by
  obtain ⟨O, jy, jz, g, orth, hand, diag, field⟩ := real_principal_frame hp
  obtain ⟨S, T, inv, axes, bonds⟩ := NoHigherLocalCharges.SpinFrame.axes_and_bond_in_frame O orth hand
  refine ⟨S, T, _, _, _, jz, jy, g, inv, IsingTransverse.spin_isHermitian _, IsingTransverse.spin_isHermitian _,
    IsingTransverse.spin_isHermitian _, axes 2, axes 0, axes 1, fun N hN => ?_⟩
  let q : Parameters := ⟨diagonal ![0, jy, jz], ![g, 0, 0]⟩
  have coord : NoHigherLocalCharges.SpinFrame.coordinates p O = q := by
    simp [q, NoHigherLocalCharges.SpinFrame.coordinates, diag, field]
  have cbond := (bonds p).trans (congrArg bondDensity coord)
  have back : p.b = O.mulVec ![g, 0, 0] := by
    rw [← field, Matrix.mulVec_mulVec, mul_eq_one_comm.mp orth, Matrix.one_mulVec]
  have component (i : Fin 3) : p.b i = g * O i 0 := by
    rw [back]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have direction : spin p.b = (g : ℂ) • spin (O.col 0) := by
    simp only [spin, component, Complex.ofReal_mul, Finset.smul_sum, smul_smul, Matrix.col, Matrix.transpose_apply]
  have cfield : S * spin p.b * T = spin q.b := by
    rw [direction, Matrix.mul_smul, Matrix.smul_mul, axes 0]
    simp [q, spin, axis, Fin.sum_univ_three]
  change conj S T (hamiltonian .periodic p N) = hamiltonian .periodic q N
  simp only [hamiltonian, hN, ↓reduceDIte, field_eq, Chain.translationSum, conj_add, conj_sum,
    conj_embed inv, conj_site inv, cbond, cfield]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField
