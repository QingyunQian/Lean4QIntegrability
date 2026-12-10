module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Endpoint
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RowDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Matrix.Normed

/-! The regular transfer at the negative endpoint recovers the XXZ Hamiltonian
with axial coupling opposite to the planar coupling, for either parity of the ring. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin Aux)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian bondDensity)
open scoped Matrix.Norms.Elementwise

/-- The derivative of the endpoint vertex in auxiliary–physical order is `−Z ⊗ Z`. -/
noncomputable def regularDerivative : Op Spin (Fin 2) := -PauliString.toOp (fun _ : Fin 2 => Pauli.Z)

private theorem vertex_derivative (s t : Spin) :
    HasDerivAt (fun z => vertex z s t) (fun a b => regularDerivative ![a,s] ![b,t] : Aux) 0 := by
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  have affine (z : ℂ) : vertex z s t a b =
      XXX.vertex 0 s t a b + z * regularDerivative ![a,s] ![b,t] := by
    fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;>
      norm_num [vertex, weights, XXX.vertex, regularDerivative, Matrix.neg_apply,
        PauliString.toOp, Pauli.matrix, Fin.prod_univ_two] <;> ring
  simp_rw [affine]
  simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (regularDerivative ![a,s] ![b,t])).const_add
    (XXX.vertex 0 s t a b)

private theorem derivative_marked (N : ℕ) :
    HasDerivAt (transfer N) (∑ i : Fin N, markedTrace i regularDerivative) 0 := by
  apply hasDerivAt_pi.mpr
  intro s
  apply hasDerivAt_pi.mpr
  intro t
  let f (i : Fin N) (z : ℂ) := vertex z (s i) (t i)
  let v (i : Fin N) : Aux := fun a b => regularDerivative ![a, s i] ![b, t i]
  have d := ordered_derivative f v 0 (fun i => vertex_derivative (s i) (t i))
  have tr := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hasDerivAt_pi.mp (hasDerivAt_pi.mp d a) a
  convert tr using 1
  · rfl
  · simp only [Matrix.sum_apply, markedTrace, Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_comm]
    simp only [insertion, f, v, vertex_zero]

/-- At zero, differentiation inserts the two-spin endpoint derivative on each
oriented bond, followed by the regular translation. -/
theorem transfer_hasDerivAt_zero {N : ℕ} (hN : 2 ≤ N) :
    HasDerivAt (transfer N)
      (Chain.translationSum .periodic hN (regularDerivative * XXX.swap 0 1) * transfer N 0) 0 := by
  have d := derivative_marked N
  simp_rw [markedTrace_eq hN] at d
  rw [← Finset.sum_mul] at d
  rw [transfer_zero]
  have total : (∑ i : Fin N, Op.embed (Chain.shift ((finRotate N).symm i) hN)
      (regularDerivative * XXX.swap 0 1)) = Chain.translationSum .periodic hN
        (regularDerivative * XXX.swap 0 1) := (finRotate N).symm.sum_comp
          (fun j => Op.embed (Chain.shift j hN) (regularDerivative * XXX.swap 0 1))
  rw [total] at d
  exact d

private theorem inverse_zero {N : ℕ} (hN : 0 < N) : transfer N 0 * (transfer N 0)⁻¹ = 1 := by
  rw [transfer_zero, XXX.transfer_zero_inv N hN, XXX.transfer_zero N hN, ← XXX.sitePermutation_mul]
  change XXX.sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
  rw [inv_mul_cancel]
  exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)

/-- The right logarithmic derivative is exactly the sum of the checked local
derivatives, with no parity condition. -/
theorem logarithmic_derivative_zero {N : ℕ} (hN : 2 ≤ N) :
    deriv (transfer N) 0 * (transfer N 0)⁻¹ =
      Chain.translationSum .periodic hN (regularDerivative * XXX.swap 0 1) := by
  have d : deriv (transfer N) 0 =
      Chain.translationSum .periodic hN (regularDerivative * XXX.swap 0 1) * transfer N 0 :=
    (transfer_hasDerivAt_zero hN).deriv
  rw [d, Matrix.mul_assoc, inverse_zero (by omega), mul_one]

/-- The endpoint logarithmic derivative commutes with every spectral value. -/
theorem logarithmic_derivative_commute {N : ℕ} (hN : 2 ≤ N) (z : ℂ) :
    Commute (deriv (transfer N) 0 * (transfer N 0)⁻¹) (transfer N z) := by
  let T := transfer N 0
  let S := transfer N z
  have reg : T * T⁻¹ = 1 := inverse_zero (by omega)
  have rev := mul_eq_one_comm.mp reg
  have comm : Commute T S := transfer_commute N 0 z
  have inv : Commute T⁻¹ S := by
    calc
      T⁻¹ * S = T⁻¹ * (S * T) * T⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, reg, mul_one]
      _ = S * T⁻¹ := by rw [← comm.eq, ← Matrix.mul_assoc, rev, one_mul]
  apply Commute.mul_left _ inv
  open scoped Matrix.Norms.Operator in
  have derivComm : Commute (deriv (transfer N) 0) S := by
    have d := transfer_hasDerivAt_zero hN
    have left := d.mul_const S
    have right := d.const_mul S
    rw [show (fun u => transfer N u * S) = (fun u => S * transfer N u) from
      funext fun u => (transfer_commute N u z).eq] at left
    have d' : deriv (transfer N) 0 =
        Chain.translationSum .periodic hN (regularDerivative * XXX.swap 0 1) * T := d.deriv
    rw [d']
    exact left.unique right
  exact derivComm

/-- Exchanging the input legs of the endpoint derivative gives the model's
two-spin Pauli density after doubling and adding the identity. -/
theorem bondDensity_eq_derivative (p : Parameters) (J : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, -J]) :
    bondDensity p = (J : ℂ) • ((2 : ℕ) • (regularDerivative * XXX.swap 0 1) + 1) := by
  rw [bondDensity_eq_xxzBond p J (-J) shape]
  have local_eq : xxzBond 1 (-1) = (2 : ℕ) • (regularDerivative * XXX.swap 0 1) + 1 := by
    ext s t
    have coords (x : Fin 2 → Spin) : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨a, b, rfl⟩ : ∃ a b, s = ![a, b] := ⟨_, _, coords s⟩
    obtain ⟨c, d, rfl⟩ : ∃ c d, t = ![c, d] := ⟨_, _, coords t⟩
    have swapcol (v w : Fin 2 → Spin) : v ∘ Equiv.swap 0 1 = w ↔ v = w ∘ Equiv.swap 0 1 := by
      constructor <;> rintro rfl <;> funext i <;> simp [Function.comp_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, XXX.swap_apply, swapcol, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [xxzBond, regularDerivative, PauliString.toOp, Pauli.matrix, Fin.prod_univ_two,
        Matrix.one_apply, funext_iff, Fin.forall_fin_succ, Function.comp_def,
        Equiv.swap_apply_def, Complex.I_mul_I]
  rw [← local_eq]
  simp [xxzBond, smul_add]

/-- For axial coupling `−J`, the endpoint family reconstructs the periodic
exchange up to one scalar `J` per oriented bond. The uniform field is arbitrary. -/
theorem hamiltonian_eq_logarithmic_derivative {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, -J]) :
    hamiltonian .periodic p N = (J : ℂ) •
      ((2 : ℕ) • (deriv (transfer N) 0 * (transfer N 0)⁻¹) + N • 1) +
        NoHigherLocalCharges.XXX.field p N := by
  rw [logarithmic_derivative_zero hN, NoHigherLocalCharges.XXX.hamiltonian_eq_exchange_add_field p hN,
    ← NoHigherLocalCharges.XYZZeroField.bondDensity_eq, bondDensity_eq_derivative p J shape]
  simp only [Chain.translationSum, Boundary.starts, two_nsmul, Op.embed_smul, Op.embed_add,
    Op.embed_one, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

/-- With the field along the anisotropy axis, the concrete negative-endpoint
Hamiltonian commutes with every transfer on even and odd periodic rings. -/
theorem hamiltonian_commute_transfer {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, -J]) (hx : p.b 0 = 0) (hy : p.b 1 = 0) (z : ℂ) :
    Commute (hamiltonian .periodic p N) (transfer N z) := by
  rw [hamiltonian_eq_logarithmic_derivative hN p J shape]
  apply Commute.add_left _ (axial_field_commute p hx hy z N)
  exact (((logarithmic_derivative_commute hN z).smul_left (2 : ℕ)).add_left
    ((Commute.one_left _).smul_left N)).smul_left (J : ℂ)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
