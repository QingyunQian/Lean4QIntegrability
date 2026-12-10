module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Rational
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.Field
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The symmetric-gauge six-vertex matrix with multiplicative spectral parameter.
Its weights are polynomial: the parallel weight is `q² z² − 1`, the antiparallel
diagonal weight is `q (z² − 1)`, and the spin-exchange weight is `(q² − 1) z`.
This is the usual trigonometric normalization multiplied by `q z`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open scoped Matrix.Norms.Elementwise
open XXX (swap swap_apply)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis bondDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal projector onto configurations whose two selected spins agree. -/
def parallelSpins (a b : ι) : Op (Fin 2) ι :=
  Matrix.diagonal fun s => if s a = s b then 1 else 0

/-- The six-vertex matrix on tensor factors `a,b`. Its action preserves the two spins'
sum and leaves every other factor fixed. -/
noncomputable def rMatrix (a b : ι) (q z : ℂ) : Op (Fin 2) ι :=
  (q ^ 2 * z ^ 2 - 1 - q * (z ^ 2 - 1) - (q ^ 2 - 1) * z) • parallelSpins a b +
    (q * (z ^ 2 - 1)) • 1 + ((q ^ 2 - 1) * z) • swap a b

private theorem left_action (a b : ι) (q z : ℂ) (M : Op (Fin 2) ι) (s t : ι → Fin 2) :
    (rMatrix a b q z * M) s t =
      (if s a = s b then q ^ 2 * z ^ 2 - 1 - (q ^ 2 - 1) * z else q * (z ^ 2 - 1)) * M s t +
        (q ^ 2 - 1) * z * M (s ∘ Equiv.swap a b) t := by
  have act : (swap (B := Fin 2) a b * M) s t = M (s ∘ Equiv.swap a b) t := by
    simp [Matrix.mul_apply, swap_apply, ite_mul]
  simp only [rMatrix, add_mul, Matrix.smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, parallelSpins, Matrix.diagonal_mul, act]
  split <;> simp [*]
  ring

private theorem swap01 (a b c : Fin 2) :
    (![a, b, c] : Fin 3 → Fin 2) ∘ Equiv.swap 0 1 = ![b, a, c] := by
  funext i; fin_cases i <;> rfl

private theorem swap02 (a b c : Fin 2) :
    (![a, b, c] : Fin 3 → Fin 2) ∘ Equiv.swap 0 2 = ![c, b, a] := by
  funext i; fin_cases i <;> rfl

private theorem swap12 (a b c : Fin 2) :
    (![a, b, c] : Fin 3 → Fin 2) ∘ Equiv.swap 1 2 = ![a, c, b] := by
  funext i; fin_cases i <;> rfl

/-- Multiplicative Yang–Baxter equation on the three physical spin factors. -/
theorem yangBaxter (q x y : ℂ) :
    rMatrix (0 : Fin 3) 1 q x * rMatrix 0 2 q (x * y) * rMatrix 1 2 q y =
      rMatrix 1 2 q y * rMatrix 0 2 q (x * y) * rMatrix 0 1 q x := by
  have action (M : Op (Fin 2) (Fin 3)) :
      rMatrix 0 1 q x * (rMatrix 0 2 q (x * y) * (rMatrix 1 2 q y * M)) =
      rMatrix 1 2 q y * (rMatrix 0 2 q (x * y) * (rMatrix 0 1 q x * M)) := by
    ext s t
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, s = ![a, b, c] := by
      exact ⟨s 0, s 1, s 2, funext (fun i => by fin_cases i <;> rfl)⟩
    simp only [left_action, swap01, swap02, swap12, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num <;> ring
  simpa only [mul_one, Matrix.mul_assoc] using action 1

/-- At spectral parameter one the regular value is the swap times `q² − 1`. -/
theorem regular (a b : ι) (q : ℂ) : rMatrix a b q 1 = (q ^ 2 - 1) • swap a b := by
  simp [rMatrix]

/-- The two parallel-spin entries of the derivative are `2q²`; the antiparallel
diagonal and exchange entries are `2q` and `q²−1`, respectively. -/
noncomputable def regularDerivative (a b : ι) (q : ℂ) : Op (Fin 2) ι :=
  (2 * q ^ 2 - 2 * q - (q ^ 2 - 1)) • parallelSpins a b + (2 * q) • 1 + (q ^ 2 - 1) • swap a b

theorem hasDerivAt_regular (a b : ι) (q : ℂ) :
    HasDerivAt (rMatrix a b q) (regularDerivative a b q) 1 := by
  have sq : HasDerivAt (fun z : ℂ => z ^ 2) 2 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).fun_pow 2
  have parallel : HasDerivAt (fun z : ℂ => q ^ 2 * z ^ 2 - 1) (2 * q ^ 2) 1 := by
    rw [mul_comm (2 : ℂ) (q ^ 2)]
    exact (sq.const_mul (q ^ 2)).sub_const 1
  have diagonal : HasDerivAt (fun z : ℂ => q * (z ^ 2 - 1)) (2 * q) 1 := by
    simpa only [mul_comm q 2] using (sq.sub_const 1).const_mul q
  have flip : HasDerivAt (fun z : ℂ => (q ^ 2 - 1) * z) (q ^ 2 - 1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_mul (q ^ 2 - 1)
  apply hasDerivAt_pi.mpr
  intro s
  apply hasDerivAt_pi.mpr
  intro t
  exact ((((parallel.sub diagonal).sub flip).mul_const (parallelSpins a b s t)).add
    (diagonal.mul_const ((1 : Op (Fin 2) ι) s t))).add (flip.mul_const (swap a b s t))

/-- The inverse regular value used in the right logarithmic derivative. -/
theorem inverse_regular (a b : ι) (q : ℂ) (hq : q ^ 2 ≠ 1) :
    (rMatrix a b q 1)⁻¹ = (q ^ 2 - 1)⁻¹ • swap a b := by
  apply Matrix.inv_eq_right_inv
  rw [regular, Matrix.smul_mul, Matrix.mul_smul, XXX.swap_mul_self, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr hq), one_smul]

/-- At each of the two isotropic parameter values the polynomial matrix vanishes
at the regular point. -/
theorem regular_degenerate (a b : ι) :
    rMatrix a b 1 1 = 0 ∧ rMatrix a b (-1) 1 = 0 := by
  constructor <;> rw [regular] <;> norm_num

/-- Pauli exchange density in axes with the anisotropy along Z. -/
noncomputable def xxzBond (planar axial : ℂ) : Op (Fin 2) (Fin 2) :=
  planar • (PauliString.toOp (fun _ => Pauli.X) + PauliString.toOp (fun _ => Pauli.Y)) +
    axial • PauliString.toOp (fun _ => Pauli.Z)

/-- The regular derivative multiplied by the swap, in the model's Pauli normalization. -/
theorem derivative_mul_swap (q : ℂ) :
    regularDerivative (0 : Fin 2) 1 q * swap 0 1 =
      xxzBond q ((q ^ 2 + 1) / 2) + ((3 * q ^ 2 - 1) / 2) • 1 := by
  rw [regularDerivative, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, XXX.swap_mul_self]
  ext s t
  have coords (x : Fin 2 → Fin 2) : x = ![x 0, x 1] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨a, b, rfl⟩ : ∃ a b, s = ![a, b] := ⟨_, _, coords s⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d, t = ![c, d] := ⟨_, _, coords t⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [parallelSpins, Matrix.diagonal_mul, xxzBond, Matrix.add_apply, Matrix.smul_apply,
      swap_apply, Matrix.one_apply, PauliString.toOp, Pauli.matrix, Fin.prod_univ_two,
      funext_iff, Fin.forall_fin_succ, Function.comp_def, Equiv.swap_apply_def, Complex.I_mul_I] <;> ring

/-- At a nondegenerate regular point the logarithmic derivative gives the XXZ bond
up to a scalar identity, with `Jz/Jxy = (q²+1)/(2q)` for nonzero q. -/
theorem logarithmic_derivative (q : ℂ) (hq : q ^ 2 ≠ 1) :
    (q ^ 2 - 1) • (deriv (rMatrix (0 : Fin 2) 1 q) 1 * (rMatrix 0 1 q 1)⁻¹) =
      xxzBond q ((q ^ 2 + 1) / 2) + ((3 * q ^ 2 - 1) / 2) • 1 := by
  have d : deriv (rMatrix (0 : Fin 2) 1 q) 1 = regularDerivative 0 1 q :=
    (hasDerivAt_regular _ _ _).deriv
  rw [d, inverse_regular _ _ _ hq, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (sub_ne_zero.mpr hq), one_smul, derivative_mul_swap]

/-- The nonisotropic anisotropies, including the easy-plane regime, admit a
possibly complex nondegenerate multiplicative parameter. -/
theorem exists_regular_parameter (Δ : ℂ) (pos : Δ ≠ 1) (neg : Δ ≠ -1) :
    ∃ q : ℂ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ q ^ 2 + 1 = 2 * q * Δ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (Δ ^ 2 - 1) (by decide : 0 < 2)
  let q := Δ + r
  have rel : q ^ 2 + 1 = 2 * q * Δ := by dsimp [q]; linear_combination hr
  refine ⟨q, fun zero => ?_, fun reg => ?_, rel⟩
  · simp [zero] at rel
  · rcases sq_eq_one_iff.mp reg with plus | minus
    · apply pos
      rw [plus] at rel
      linear_combination -rel / 2
    · apply neg
      rw [minus] at rel
      linear_combination rel / 2

/-- Identify the concrete real model density once the simple axis is Z. -/
theorem bondDensity_eq_xxzBond (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) :
    bondDensity p = xxzBond J K := by
  have pair (a : Pauli) : (![a, a] : Fin 2 → Pauli) = fun _ => a := by
    funext i; fin_cases i <;> rfl
  simp [bondDensity, shape, xxzBond, Matrix.diagonal, Fin.sum_univ_three, axis, pair, smul_add]

/-- Recover the real exchange density from the local logarithmic derivative. -/
theorem bondDensity_eq_derivative (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (q : ℂ) (nz : q ≠ 0) (reg : q ^ 2 ≠ 1)
    (weights : 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ)) :
    bondDensity p = ((J : ℂ) / q) • ((q ^ 2 - 1) •
      (deriv (rMatrix (0 : Fin 2) 1 q) 1 * (rMatrix 0 1 q 1)⁻¹) - ((3 * q ^ 2 - 1) / 2) • 1) := by
  rw [logarithmic_derivative q reg, add_sub_cancel_right, bondDensity_eq_xxzBond p J K shape]
  have z : ((J : ℂ) / q) * ((q ^ 2 + 1) / 2) = K := by
    field_simp
    linear_combination -weights
  simp [xxzBond, smul_add, smul_smul, div_mul_cancel₀ _ nz, z]

/-- On every periodic ring admitting a bond, including the two-site ring with two directed
bonds, the exchange is the sum of the local logarithmic derivatives. The model's uniform
field contributes its separate on-site sum. -/
theorem hamiltonian_eq_sum_derivatives {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (q : ℂ) (nz : q ≠ 0) (reg : q ^ 2 ≠ 1)
    (weights : 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ)) :
    Lean4QIntegrability.SpinHalfNearestNeighbor.hamiltonian .periodic p N =
      Chain.translationSum .periodic hN (((J : ℂ) / q) • ((q ^ 2 - 1) •
        (deriv (rMatrix (0 : Fin 2) 1 q) 1 * (rMatrix 0 1 q 1)⁻¹) - ((3 * q ^ 2 - 1) / 2) • 1)) +
        NoHigherLocalCharges.XXX.field p N := by
  rw [← bondDensity_eq_derivative p J K shape q nz reg weights,
    NoHigherLocalCharges.XYZZeroField.bondDensity_eq]
  exact NoHigherLocalCharges.XXX.hamiltonian_eq_exchange_add_field p hN

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
