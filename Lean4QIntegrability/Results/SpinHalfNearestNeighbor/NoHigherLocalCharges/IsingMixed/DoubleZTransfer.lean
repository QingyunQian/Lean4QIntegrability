module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.DoubleZ
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

private theorem phaseX_ne : zPhase .X ≠ 0 := by
  intro he; have := congrArg Complex.im he; norm_num [zPhase,Pauli.phase] at this

private theorem phaseY_ne : zPhase .Y ≠ 0 := by
  intro he; have := congrArg Complex.im he; norm_num [zPhase,Pauli.phase] at this

private theorem xY : xPhase .Y = zPhase .X := rfl
private theorem xX : xPhase .X = 0 := sub_self _

/-- After eliminating one-Z coefficients at the top, an X endpoint kills
all coefficients one level down whose other endpoint is transverse. -/
theorem lower_Xleft {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (mid : PauliWord n) (b : Pauli) (hb : Transverse b) :
    (placed s (frame .X mid b)).coeff Q = 0 := by
  have nJ : (p.J : ℂ) ≠ 0 := by exact_mod_cast hp.1
  have z (a : Pauli) (ne : zPhase a ≠ 0) : (placed s (frame .X mid (a.combine .Z))).coeff Q = 0 := by
    have eq := boundary_right hN p hp hQ s a .X mid (Or.inl rfl)
    rw [xX,zero_mul,mul_zero,add_zero] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nJ)).resolve_left ne
  rcases hb with rfl | rfl
  · exact z .Y phaseY_ne
  · exact z .X phaseX_ne

theorem lower_Xright {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (mid : PauliWord n) (b : Pauli) (hb : Transverse b) :
    (placed s (frame b mid .X)).coeff Q = 0 := by
  have : NeZero N := ⟨by omega⟩
  let j := s - Fin.ofNat N 1
  have prev : offset j 1=s := by simp [offset_eq_add,j]
  have nJ : (p.J : ℂ) ≠ 0 := by exact_mod_cast hp.1
  have z (a : Pauli) (ne : zPhase a ≠ 0) : (placed s (frame (a.combine .Z) mid .X)).coeff Q = 0 := by
    have eq := boundary_left hN p hp hQ j a .X mid (Or.inl rfl)
    rw [xX,zero_mul,mul_zero,add_zero,prev] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nJ)).resolve_left ne
  rcases hb with rfl | rfl
  · exact z .Y phaseY_ne
  · exact z .X phaseX_ne

private theorem strip_phase {a b x y : ℂ}
    (h : a * (zPhase .X * x) + b * (zPhase .X * y) = 0) : a*x+b*y=0 := by
  have hz : zPhase .X * (a*x+b*y)=0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left phaseX_ne

theorem YY_from_right {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (mid : PauliWord n) :
    (p.J : ℂ)*(placed s (frame .Y mid .Y)).coeff Q +
      (p.g : ℂ)*(placed s (frame .Z (Fin.snoc mid .X) .Z)).coeff Q = 0 := by
  have e := boundary_right hN p hp hQ s .X .Y mid (Or.inr rfl)
  rw [xY] at e
  exact strip_phase e

theorem doubleZ_transfer {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (mid : PauliWord n) :
    (placed s (frame .Z (Fin.cons .X mid) .Z)).coeff Q =
      (placed (offset s 1) (frame .Z (Fin.snoc mid .X) .Z)).coeff Q := by
  have l := boundary_left hN p hp hQ s .X .Y mid (Or.inr rfl)
  rw [xY] at l
  have e := strip_phase l
  have r := YY_from_right hN p hp hQ (offset s 1) mid
  have diff : (p.g : ℂ)*((placed s (frame .Z (Fin.cons .X mid) .Z)).coeff Q -
      (placed (offset s 1) (frame .Z (Fin.snoc mid .X) .Z)).coeff Q) = 0 := by
    change (p.J : ℂ)*(placed (offset s 1) (frame .Y mid .Y)).coeff Q +
      (p.g : ℂ)*(placed s (frame .Z (Fin.cons .X mid) .Z)).coeff Q = 0 at e
    linear_combination e-r
  exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left (by exact_mod_cast hp.2.1))

theorem doubleZ_head_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (a : Pauli) (mid : PauliWord n) (ha : a ≠ .X) :
    (placed s (frame .Z (Fin.cons a mid) .Z)).coeff Q = 0 := by
  have e := boundary_left hN p hp hQ s a .Y mid (Or.inr rfl)
  have z : zPhase a * (placed (offset s 1) (frame (a.combine .Z) mid .Y)).coeff Q = 0 := by
    cases a with
    | X => exact (ha rfl).elim
    | I => simp [zPhase,Pauli.phase]
    | Z => simp [zPhase,Pauli.phase]
    | Y => rw [show Pauli.Y.combine .Z = .X from rfl,lower_Xleft hN p hp hQ _ _ _ (Or.inr rfl),mul_zero]
  rw [z,mul_zero,zero_add,xY] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by exact_mod_cast hp.2.1))).resolve_left phaseX_ne

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
