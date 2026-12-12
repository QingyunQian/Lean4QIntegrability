module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.AxisCharges
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Mathlib.Tactic.FinCases

/-! A unit-modulus twist on an XXZ bond gives an arbitrary oriented
transverse hopping amplitude. The same hopping occurs on the closing bond. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial

open Lean4QIntegrability.SpinHalfNearestNeighbor
open XXZAxialField (axisParameters)

def chiralAxis (x d K b : ℝ) : Parameters :=
  ⟨!![x,d,0; -d,x,0; 0,0,K], ![0,0,b]⟩

private theorem bondTwist {J x d : ℝ} (K b : ℝ) {z : ℂ}
    (forward : z * J = (x : ℂ) + Complex.I * d)
    (backward : z⁻¹ * J = (x : ℂ) - Complex.I * d) :
    blockTwist z (bondDensity (axisParameters J K b)) = bondDensity (chiralAxis x d K b) := by
  ext s t
  have cfg (v : Config 2) : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [cfg s, cfg t]
  generalize s 0 = a; generalize s 1 = c; generalize t 0 = e; generalize t 1 = f
  fin_cases a <;> fin_cases c <;> fin_cases e <;> fin_cases f <;>
    norm_num [blockTwist, axisParameters, bondDensity, chiralAxis, axis, number, moment,
      Fin.sum_univ_two, Fin.sum_univ_three, PauliString.toOp, Fin.prod_univ_two,
      Pauli.matrix, Matrix.diagonal_apply, Matrix.one_apply, Complex.I_mul_I] <;>
    first | linear_combination 2 * forward | linear_combination 2 * backward

private theorem twist_diagonal {N : ℕ} (z : ℂ) (d : Config N → ℂ) :
    twist z (Matrix.diagonal d) = Matrix.diagonal d := by
  ext s t
  by_cases eq : s = t
  · subst t; simp [twist_apply, displacement]
  · simp [twist_apply, Matrix.diagonal_apply_ne _ eq]

theorem twist_hamiltonian {N : ℕ} (room : 8 < N) {J x d : ℝ} (K b : ℝ) {z : ℂ}
    (forward : z * J = (x : ℂ) + Complex.I * d)
    (backward : z⁻¹ * J = (x : ℂ) - Complex.I * d) :
    twist z (hamiltonian .periodic (axisParameters J K b) N) = hamiltonian .periodic (chiralAxis x d K b) N := by
  have two : 2 ≤ N := by omega
  simp only [hamiltonian, dite_eq_left two, map_add, map_sum, map_smul,
    Chain.translationSum, twist_embed _ _ (by omega : 2 * 2 ^ 2 < N), bondTwist K b forward backward]
  simp [axisParameters, chiralAxis, axis, Fin.sum_univ_three, totalZ, ← map_sum, ← map_smul,
    twist_diagonal]

private theorem axis_neutral {N : ℕ} (room : 8 < N) (J K b : ℝ) :
    Neutral (hamiltonian .periodic (axisParameters J K b) N) := by
  have shape : chiralAxis J 0 K b = axisParameters J K b := by
    unfold chiralAxis axisParameters
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have equal := twist_hamiltonian (N := N) (z := 1) (J := J) (x := J) (d := 0) room K b (by simp) (by simp)
  rw [shape] at equal
  exact equal ▸ twist_neutral (1 : ℂ) (hamiltonian .periodic (axisParameters J K b) N)

/-- Choose the sign of the untwisted planar coupling so the positive rational
endpoint is unnecessary. The negative endpoint has its own additive charges. -/
private theorem polar (x d K : ℝ) (hd : d ≠ 0) :
    ∃ (J : ℝ) (z : ℂ), J ≠ 0 ∧ K ≠ J ∧ z ≠ 0 ∧ star z = z⁻¹ ∧
      z * J = (x : ℂ) + Complex.I * d ∧ z⁻¹ * J = (x : ℂ) - Complex.I * d := by
  let w : ℂ := (x : ℂ) + Complex.I * d
  have hw : w ≠ 0 := by
    intro eq
    apply hd
    simpa [w] using congrArg Complex.im eq
  have pos := norm_pos_iff.mpr hw
  let J := if K = ‖w‖ then -‖w‖ else ‖w‖
  have nz : J ≠ 0 := by dsimp [J]; split <;> linarith
  have diff : K ≠ J := by dsimp [J]; split <;> grind
  have sq : (J : ℂ) * (J : ℂ) = w * star w := by
    rw [Complex.star_def, Complex.mul_conj']
    have rr : J * J = ‖w‖ ^ 2 := by dsimp [J]; split <;> ring
    exact_mod_cast rr
  have cJ : (J : ℂ) ≠ 0 := by exact_mod_cast nz
  let z := w / J
  have zne : z ≠ 0 := div_ne_zero hw cJ
  have fw : z * J = w := div_mul_cancel₀ _ cJ
  have unit : z * star z = 1 := by
    simp only [z, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
    exact (div_eq_one_iff_eq (mul_ne_zero cJ cJ)).mpr sq.symm
  have sz : star z = z⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact unit)
  refine ⟨J,z,nz,diff,zne,sz,fw,?_⟩
  have cc := congrArg star fw
  simpa [sz, w, Complex.star_def, mul_comm, sub_eq_add_neg] using cc

/-- All oriented axial couplings with nonzero chiral hopping admit exact
ranges growing without bound on every sufficiently large periodic chain. -/
theorem chiralAxis_satisfies (x d K b : ℝ) (hd : d ≠ 0) :
    Lean4QIntegrability.LocalConservedQuantityHierarchy.Satisfies (periodic.family (chiralAxis x d K b)) := by
  classical
  obtain ⟨J,z,nz,diff,zne,sz,fw,bw⟩ := polar x d K hd
  obtain ⟨Q,hQ⟩ := exists_neutral_axis_charges J K nz diff
  let p := chiralAxis x d K b
  let p₀ := axisParameters J K b
  have two : Lean4QIntegrability.LocalConservedQuantityHierarchy.EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, Lean4QIntegrability.LocalConservedQuantityHierarchy.EventualRangeBound (periodic.family p) t := ⟨2,two⟩
  have least := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 4 * (a + 2)^2 + 1, (show Nat.find finite < 3 by omega),
    fun a _ => ⟨by dsimp; omega, by dsimp; nlinarith⟩, fun N hN => ?_⟩
  obtain ⟨props, commutes, ranges⟩ := hQ N hN
  refine ⟨fun a => twist z (Q N (a.val+1)), fun a => ?_, fun a c => ?_⟩
  · let k := a.val+1
    have bound : 4 * (k+1)^2 < N := a.property.2
    obtain ⟨loc,exactRange⟩ := ranges k (by dsimp [k]; omega) (by nlinarith)
    obtain ⟨neutral,herm,cons⟩ := props k
    have ge : 1 ≤ k := by dsimp [k]; omega
    have geSq : 4 ≤ (k+1)^2 := by nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ k+1 by omega)]
    have hroom : 8 < N := by omega
    have mapH := twist_hamiltonian hroom K b fw bw
    refine ⟨twist_hermitian (k := k+1) (by omega) sz loc herm, ⟨twist_mem_range (k := k+1) (by omega) _ loc, ?_⟩, ?_⟩
    · change Commute (hamiltonian .periodic p N) (twist z (Q N k))
      rw [show hamiltonian .periodic p N = _ from mapH.symm]
      exact twist_commute (k := 2) (l := k+1) (by norm_num; omega) z zne
        (hamiltonian_mem_rangeLE .periodic p₀ N) loc (axis_neutral hroom J K b) neutral (cons b).symm
    · intro shorter
      apply exactRange
      rw [← twist_invert zne neutral]
      exact twist_mem_range (k := k) (by nlinarith) _ shorter
  · let k := a.val+1
    let l := c.val+1
    have ra : 4 * (k+1)^2 < N := a.property.2
    have rb : 4 * (l+1)^2 < N := c.property.2
    exact twist_commute (by omega : 2*((k+1)^2+(l+1)^2) < N) z zne
      (ranges k (by dsimp [k]; omega) (by nlinarith)).1 (ranges l (by dsimp [l]; omega) (by nlinarith)).1
      (props k).1 (props l).1 (commutes k l)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial
