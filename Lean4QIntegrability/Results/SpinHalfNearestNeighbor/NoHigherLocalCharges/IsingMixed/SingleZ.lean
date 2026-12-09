module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Raising
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.AxisModel
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

theorem sum_offset_one {N} [NeZero N] (f : Fin N → ℂ) : (∑ s, f (offset s 1)) = ∑ s, f s := by
  simpa [offset_eq_add] using Equiv.sum_comp (Equiv.addRight (Fin.ofNat N 1)) f

private theorem leading_hole {n} :
    oneLetter (0 : Fin (n+3)) (.literal .I) = Fin.cons (.literal .I) (fun _ : Fin (n+2) => LocalProbe.raising) := by
  funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [oneLetter]

private theorem trailing_hole {n} :
    oneLetter (Fin.last (n+2)) (.literal .I) = Fin.snoc (fun _ : Fin (n+2) => LocalProbe.raising) (.literal .I) := by
  funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [oneLetter]

/-- Chiba IV B. Summing the difference of the two E-probe equations around
the ring cancels the boundary translations and isolates the longitudinal field. -/
theorem oneZ_exceptional_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (t : Fin N) : (placed t (pureWord n .Z .Y)).coeff Q = 0 := by
  have : NeZero N := ⟨by omega⟩
  let B := (placed t (pureWord n .Z .Y)).coeff Q
  let f (s : Fin N) := placedContract Q s (fun _ : Fin (n+2) => LocalProbe.raising)
  let e : Fin (n+3) := 0
  let r := Fin.last (n+2)
  have D : twoZ e r = twoZ r e := by funext i; simp [twoZ,or_comm]
  have telescope (s : Fin N) :
      2 * (p.J : ℂ) * f s - 2 * (p.J : ℂ) * f (offset s 1) =
        4 * (p.h : ℂ) * (n+2 : ℕ) * Complex.I * B := by
    have left := singleZ_row hN p hp.1 hp.2.1 hQ s e r (Or.inl ⟨rfl,rfl⟩)
    have right := singleZ_row hN p hp.1 hp.2.1 hQ s r e (Or.inr ⟨rfl,rfl⟩)
    have positive : (placed s (exceptional e r)).coeff Q = B :=
      (congrArg (fun w : PauliWord (n+3) => (placed s w).coeff Q) (exceptional_left n)).trans
        (oneZ_site_independent hN p hp.1 hp.2.1 hQ s t)
    have negative : (placed s (exceptional r e)).coeff Q = -B := by
      rw [exceptional_right]
      have h := frame_antisymmetry hN p hp.1 hp.2.1 hQ s (fun _ : Fin (n+1) => Pauli.X)
      change (placed s (pureWord n .Z .Y)).coeff Q = -(placed s (pureWord n .Y .Z)).coeff Q at h
      rw [← exceptional_left,positive] at h
      rw [h,neg_neg]
    have lead : placedContract Q s (oneLetter e (.literal .I)) = f (offset s 1) := by
      rw [show e=0 from rfl,leading_hole,placedContract_cons_I _ _ _ (by omega) (by omega)]
    have trail : placedContract Q s (oneLetter r (.literal .I)) = f s := by
      rw [show r=Fin.last (n+2) from rfl,trailing_hole,placedContract_snoc_I _ _ _ (by omega)]
    rw [lead,positive,D] at left
    rw [trail,negative] at right
    linear_combination left - right
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => telescope s)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_offset_one,sub_self] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have count : ((n+2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have field : (p.h : ℂ) ≠ 0 := by exact_mod_cast hp.2.2
  have scale : (N : ℂ) * (4 * (p.h : ℂ) * (n+2 : ℕ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero hn (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) field) count) Complex.I_ne_zero)
  rw [← mul_assoc] at total
  exact (mul_eq_zero.mp total.symm).resolve_left scale

/-- All top-range terms with one Z end vanish, with arbitrary interior factors. -/
theorem singleZ_zero {N n} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (axisHamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3))
    (ends : (v 0 = .Z ∧ Transverse (v (Fin.last (n + 2)))) ∨
      (Transverse (v 0) ∧ v (Fin.last (n + 2)) = .Z)) : (placed s v).coeff Q = 0 := by
  rcases ends with ⟨l,r⟩ | ⟨l,r⟩
  · by_cases eq : v=pureWord n .Z .Y
    · rw [eq]; exact oneZ_exceptional_zero hN p hp hQ s
    · exact oneZ_other_zero hN p hp.1 hp.2.1 hQ s v (Or.inl ⟨l,r,eq⟩)
  · by_cases eq : v=pureWord n .Y .Z
    · rw [eq]
      have z := oneZ_exceptional_zero hN p hp hQ s
      change (placed s (frame .Z (fun _ : Fin (n+1) => .X) .Y)).coeff Q = 0 at z
      rw [frame_antisymmetry hN p hp.1 hp.2.1 hQ s] at z
      simpa [pureWord] using z
    · exact oneZ_other_zero hN p hp.1 hp.2.1 hQ s v (Or.inr ⟨l,r,eq⟩)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
