module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RestrictedSeries
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterSupport
public import Mathlib.RingTheory.MatrixPolynomialAlgebra

/-! At an unmarked cut the normalized inhomogeneous transfer is an ordered
product of copies of a single normalized two-site gate series. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin windowEmbed)
open Polynomial Matrix
noncomputable section

/-- Polynomial of one checked physical gate, divided by its regular weight. -/
def localGatePolynomial (q : ℂ) : Polynomial PhysicalGate :=
  matPolyEquiv (Matrix.of fun s t : Fin 2 → Spin =>
    C (q ^ 2 - 1)⁻¹ * polyVertex q (s 1) (t 0) (s 0) (t 1))

theorem localGatePolynomial_eval (q u : ℂ) :
    (localGatePolynomial q).eval (Matrix.scalar _ u) =
      (q ^ 2 - 1)⁻¹ • checkedGate (rMatrix 0 1 q (1 + u)) := by
  ext s t
  rw [localGatePolynomial, matPolyEquiv_eval]
  simp only [Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_C, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have h := congrFun (congrFun (polyVertex_eval q u (s 1) (t 0)) (s 0)) (t 1)
  rw [vertex_eq_rMatrix] at h
  have eta : ![s 0, s 1] = s := by funext i; fin_cases i <;> rfl
  simpa only [eta, Matrix.map_apply, Polynomial.coe_evalRingHom, checkedGate] using h

/-- One normalized physical gate, expressed in the displacement from one. -/
def localGateSeries (q : ℂ) : PowerSeries PhysicalGate := localGatePolynomial q

private theorem regular_checked (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) :
    (q ^ 2 - 1)⁻¹ • checkedGate (rMatrix (0 : Fin 2) 1 q 1) = 1 := by
  rw [checkedGate_eq_mul_swap, regular, Matrix.smul_mul, XXX.swap_mul_self,
    smul_smul, inv_mul_cancel₀ hq, one_smul]

theorem localGateSeries_constant (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) :
    PowerSeries.coeff 0 (localGateSeries q) = 1 := by
  change PowerSeries.coeff 0 ((localGatePolynomial q : Polynomial PhysicalGate) : PowerSeries PhysicalGate) = 1
  rw [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    ← map_zero (Matrix.scalar (Fin 2 → Spin)), localGatePolynomial_eval, add_zero, regular_checked q hq]

private theorem scaled_prod {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (a : ℂ) (f : Fin n → A) :
    (List.ofFn fun i => a • f i).prod = a ^ n • (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := f), List.prod_cons, List.prod_cons, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

private theorem cut_eval {n : ℕ} (q u : ℂ) (hq : q ^ 2 - 1 ≠ 0)
    (S : Finset (Fin (n + 1))) (off : 0 ∉ S) :
    (restrictedPolynomial q S).map (Polynomial.evalRingHom u) =
      (List.ofFn fun j : Fin n => if j.succ ∈ S then
        Op.embed (cutBond j) ((localGatePolynomial q).eval (Matrix.scalar _ u)) else 1).prod := by
  let z (i : Fin (n + 1)) := if i ∈ S then 1 + u else 1
  have front : z 0 = 1 := by simp [z, off]
  have atBond (j : Fin n) :
      (if j.succ ∈ S then Op.embed (cutBond j) ((localGatePolynomial q).eval (Matrix.scalar _ u)) else 1) =
        (q ^ 2 - 1)⁻¹ • Op.embed (cutBond j) (checkedGate (rMatrix 0 1 q (z j.succ))) := by
    by_cases active : j.succ ∈ S
    · simp only [z, active, ite_true, localGatePolynomial_eval, Op.embed_smul]
    · simp [z, active, ← Op.embed_smul, regular_checked q hq]
  simp_rw [atBond]
  rw [scaled_prod, restrictedPolynomial_eval]
  change gateTransfer (fun i => rMatrix 0 1 q (z i)) * (transfer q (n + 1) 1)⁻¹ =
    _ • cutGateProduct _
  have inverse : (transfer q (n + 1) 1)⁻¹ =
      ((q ^ 2 - 1) ^ (n + 1))⁻¹ • XXX.sitePermutation (finRotate _) :=
    Matrix.inv_eq_right_inv (by
      rw [transfer_one q _ (by omega), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ hq), one_smul, ← XXX.sitePermutation_mul]
      change XXX.sitePermutation (B := Spin) ((finRotate (n + 1))⁻¹ * finRotate _) = 1
      rw [inv_mul_cancel]
      exact Matrix.permMatrix_one (n := Fin (n + 1) → Spin) (R := ℂ))
  rw [inverse, Matrix.mul_smul, sixVertex_regular_cut q z front, smul_smul,
    pow_succ, _root_.mul_inv_rev, mul_comm _ (q ^ 2 - 1), ← mul_assoc, mul_inv_cancel₀ hq,
    one_mul, inv_pow]

private def operatorEval {N : ℕ} (u : ℂ) :
    Polynomial (Op Spin (Fin N)) →+* Op Spin (Fin N) :=
  (Polynomial.evalRingHom u).mapMatrix.comp matPolyEquiv.symm.toRingEquiv.toRingHom

private theorem operatorEval_eq {N : ℕ} (u : ℂ) (P : Polynomial (Op Spin (Fin N))) :
    operatorEval u P = P.eval (Matrix.scalar _ u) := matPolyEquiv_symm_map_eval P u

private def gateFactor {n : ℕ} (q : ℂ) (S : Finset (Fin (n + 1))) (j : Fin n) :
    Polynomial (Op Spin (Fin (n + 1))) :=
  if j.succ ∈ S then (localGatePolynomial q).map (windowEmbed (cutBond j)).toRingHom else 1

private theorem gateFactor_eval {n : ℕ} (q u : ℂ) (S : Finset (Fin (n + 1))) (j : Fin n) :
    operatorEval u (gateFactor q S j) = if j.succ ∈ S then
      Op.embed (cutBond j) ((localGatePolynomial q).eval (Matrix.scalar _ u)) else 1 := by
  by_cases active : j.succ ∈ S
  · simp only [gateFactor, active, ite_true, operatorEval_eq]
    let φ := windowEmbed (cutBond j)
    have scalar : φ.toRingHom (Matrix.scalar _ u) = Matrix.scalar _ u := φ.commutes u
    rw [← scalar, Polynomial.eval_map_apply]
    rfl
  · simp [gateFactor, active]

/-- At each unmarked cut the right-normalized row has one factor per marked
successor, acting on its predecessor and itself. The product is in site order. -/
theorem restrictedSeries_cut {n : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0)
    (S : Finset (Fin (n + 1))) (off : 0 ∉ S) :
    restrictedSeries q S = (List.ofFn fun j : Fin n => if j.succ ∈ S then
      PowerSeries.map (windowEmbed (cutBond j)).toRingHom (localGateSeries q) else 1).prod := by
  let P := (List.ofFn (gateFactor q S)).prod
  have polynomial : restrictedPolynomial q S = matPolyEquiv.symm P := by
    ext s t : 1
    apply Polynomial.funext
    intro u
    have e := cut_eval q u hq S off
    have product : operatorEval u P = (List.ofFn fun j : Fin n =>
        if j.succ ∈ S then Op.embed (cutBond j) ((localGatePolynomial q).eval (Matrix.scalar _ u)) else 1).prod := by
      dsimp only [P]
      rw [map_list_prod, List.map_ofFn]
      exact congrArg (fun f : Fin n → Op Spin (Fin (n+1)) => (List.ofFn f).prod)
        (funext fun j => gateFactor_eval q u S j)
    have matrices : (restrictedPolynomial q S).map (Polynomial.evalRingHom u) =
        (matPolyEquiv.symm P).map (Polynomial.evalRingHom u) := e.trans product.symm
    simpa only [Matrix.map_apply, Polynomial.coe_evalRingHom] using congrFun (congrFun matrices s) t
  have series : restrictedSeries q S = Polynomial.coeToPowerSeries.ringHom P := by
    apply PowerSeries.ext
    intro k
    ext s t
    simp [restrictedSeries, polynomial, Polynomial.coeToPowerSeries.ringHom_apply,
      matPolyEquiv_symm_apply_coeff]
  rw [series]
  dsimp only [P]
  rw [map_list_prod, List.map_ofFn]
  apply congrArg (fun f : Fin n → PowerSeries (Op Spin (Fin (n + 1))) => (List.ofFn f).prod)
  funext j
  by_cases active : j.succ ∈ S
  · simp only [Function.comp_apply, gateFactor, active, ite_true]
    apply PowerSeries.ext
    intro k
    simp [Polynomial.coeToPowerSeries.ringHom_apply, localGateSeries]
  · simp [gateFactor, active]

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
