module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ForwardProjection
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.OneDefect

import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)

/-- Leading X followed by an all-Y word at one lower range. -/
noncomputable def alpha {N} (Q : Op (Fin 2) (Fin N)) (pos : Fin N) (n : ℕ) : ℂ :=
  (placed pos (Fin.cons .X (allY (n + 1)))).coeff Q

private theorem snoc_Y (n : ℕ) : Fin.snoc (allY n) .Y = allY (n + 1) := by
  funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [allY]

theorem alpha_at {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos ref : Fin N) :
    alpha Q pos n = (s : ℂ) * entry Q ref .X (allY (n + 1)) .Z := by
  let : NeZero N := ⟨by omega⟩
  let pred := pos - Fin.ofNat N 1
  have move : offset pred 1 = pos := by simp [pred, offset_eq_add]
  have sh := endpoint_shape size c d s t g hd Q hc hQ pred
  have input := row_edges size c d s t g Q hc hQ pred .X .Y (by decide) (by decide) (allY (n + 1))
  have vanish : (fun u : PauliWord (n + 1) => entry Q pred .X u .Y) = fun _ => 0 :=
    funext fun u => (sh u).xy
  rw [vanish, action_zero, zero_add, edges_xy c d s t g _ sh (allY (n + 1)) rfl] at input
  have nz : (d : ℂ) * (2*Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (by norm_num)
  have link := sub_eq_zero.mp ((mul_eq_zero.mp input).resolve_left nz)
  rw [entry_left_I _ _ _ _ (by omega), move, ← Fin.cons_snoc_eq_snoc_cons] at link
  change (placed pos (Fin.cons .X (Fin.snoc (allY n) .Y))).coeff Q = _ at link
  rw [snoc_Y] at link
  have constant := forward_shape size c d s t g hd Q hc hQ ref pred (allY (n + 1))
  rw [ite_eq_left (show allY (n + 1) = fun _ => .Y by rfl)] at constant
  exact link.trans (congrArg (fun z => (s : ℂ)*z) constant)

/-- The shorter coefficients that telescope between adjacent positions
of the Z defect. Its two possible last letters have weights d and -c. -/
noncomputable def lowerPair {N n} (Q : Op (Fin 2) (Fin N)) (pos : Fin N) (c d : ℝ) (u : PauliWord n) : ℂ :=
  (d : ℂ) * (placed pos (frame .X u .Z)).coeff Q - (c : ℂ) * (placed pos (frame .X u .X)).coeff Q

theorem defect_equation {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos ref : Fin N) (i : Fin (n + 1)) :
    let w := oneZ i
    (s*d : ℝ) * (entry Q ref .X (allY (n + 1)) .Z) +
      (if i=0 then 0 else lowerPair Q (offset pos 1) c d (Fin.tail w)) +
      (if i=Fin.last n then (d : ℂ) * alpha Q pos n else -lowerPair Q pos c d (Fin.init w)) = 0 := by
  classical
  let A := entry Q ref .X (allY (n + 1)) .Z
  let w := oneZ i
  have sh := endpoint_shape size c d s t g hd Q hc hQ pos
  have xz := row_edges size c d s t g Q hc hQ pos .X .Z (by decide) (by decide) w
  have xx := row_edges size c d s t g Q hc hQ pos .X .X (by decide) (by decide) w
  have absent : (fun u : PauliWord (n + 1) => entry Q pos .X u .X) = fun _ => 0 := funext fun u => (sh u).xx
  have forward : (fun u : PauliWord (n + 1) => entry Q pos .X u .Z) = uniformCoeff A :=
    funext fun u => forward_shape size c d s t g hd Q hc hQ ref pos u
  rw [absent, action_zero, zero_add] at xx
  rw [forward, oneZ_action] at xz
  have eq := edges_forward c d s t g (entry Q pos) sh w
  rw [xx, mul_zero, sub_zero, show edges c d s t g (entry Q pos) .X .Z w = -(((s*d : ℝ) : ℂ)*(2*Complex.I)*A) by
    linear_combination xz] at eq
  have left (h : i ≠ 0) : w 0 = .Y := by simp [w,oneZ,allY,Ne.symm h]
  have right (h : i ≠ Fin.last n) : w (Fin.last n) = .Y := by simp [w,oneZ,allY,Ne.symm h]
  have l (y : Pauli) :
      entry Q pos .I (Fin.cons .X (Fin.tail w)) y =
      (placed (offset pos 1) (frame .X (Fin.tail w) y)).coeff Q := by
    rw [entry_left_I _ _ _ _ (by omega), frame_as_snoc]
  have r (y : Pauli) :
      entry Q pos .X (Fin.snoc (Fin.init w) y) .I =
      (placed pos (frame .X (Fin.init w) y)).coeff Q := by
    rw [entry_right_I _ _ _ _ (by omega), frame]
  have rightmost (h : i = Fin.last n) : Fin.snoc (Fin.init w) .Y = allY (n + 1) := by
    have inh : Fin.init w = allY n := by
      funext a
      have ne : a.castSucc ≠ i := by
        rw [h]; exact Fin.castSucc_ne_last a
      simp [Fin.init, w, oneZ, allY, Function.update_of_ne ne]
    rw [inh, snoc_Y]
  have newAlpha (h : i=Fin.last n) : entry Q pos .X (Fin.snoc (Fin.init w) .Y) .I = alpha Q pos n := by
    rw [rightmost h, entry_right_I _ _ _ _ (by omega)]; rfl
  have nz : (d : ℂ) * (2*Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (by norm_num)
  apply (mul_left_injective₀ nz)
  dsimp only
  change ((((s*d : ℝ) : ℂ)*A + (if i=0 then 0 else lowerPair Q (offset pos 1) c d (Fin.tail w))) +
    (if i=Fin.last n then (d : ℂ)*alpha Q pos n else -lowerPair Q pos c d (Fin.init w))) * _ = _
  by_cases first : i=0 <;> by_cases last : i=Fin.last n
  all_goals
    first | rw [ite_eq_left first] | rw [ite_eq_right first]
    first | rw [ite_eq_left last] | rw [ite_eq_right last]
    first | have head : w 0 = .Z := by simp [w, oneZ, first] | have head := left first
    first | have tail : w (Fin.last n) = .Z := by simp [w, oneZ, last] | have tail := right last
    simp only [head, tail, skew, Pauli.phase, Pauli.combine, l, r,
      sub_self, zero_mul, mul_zero, zero_add, add_zero, A, lowerPair] at eq ⊢
    try rw [← r, newAlpha last] at eq
    linear_combination -eq

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
