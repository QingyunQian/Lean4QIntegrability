module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.TransferEquation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)

/-- In an eigenbasis of V, the right axis is Z, the left axis is d X + c Z,
and their normalized cross product is -Y when d > 0. -/
def canonical (c d s t g : ℝ) : Parameters where
  J := !![0, 0, d; 0, 0, 0; 0, 0, c]
  b := ![s*d, -g, s*c + t]

/-- Highest-span equations for a right axis Z and a left axis in XZ. -/
theorem rank_one_transfer {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos : Fin N)
    (i j : Fin 3) (y z : Pauli) (mid : PauliWord n) :
    ((![d, 0, c] i : ℝ) : ℂ) * skew y .Z *
        entry Q (offset pos 1) (y.combine .Z) (Fin.snoc mid z) (axis j) +
      (if j=2 then (d : ℂ) * skew z .X * entry Q pos (axis i) (Fin.cons y mid) (z.combine .X) +
        (c : ℂ) * skew z .Z * entry Q pos (axis i) (Fin.cons y mid) (z.combine .Z) else 0) = 0 := by
  have eq := transfer_equation size (canonical c d s t g) Q hc hQ pos i j y z mid
  fin_cases i <;> fin_cases j <;> simp [axis] <;>
    simpa [canonical, axis, Fin.sum_univ_three] using eq

/-- Conditions on the nine strict endpoint coefficients. The only possible
endpoint tensors are (d X + c Z) ⊗ Z and Z ⊗ (d X + c Z). -/
structure Shape (c d : ℝ) (T : Pauli → Pauli → ℂ) : Prop where
  xx : T .X .X = 0
  xy : T .X .Y = 0
  yx : T .Y .X = 0
  yy : T .Y .Y = 0
  yz : T .Y .Z = 0
  zy : T .Z .Y = 0
  zz : (d : ℂ) * T .Z .Z = (c : ℂ) * (T .X .Z + T .Z .X)

theorem endpoint_shape {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos : Fin N) (w : PauliWord (n + 1)) :
    Shape c d (fun x z => entry Q pos x w z) := by
  let : NeZero N := ⟨by omega⟩
  let prev := pos - Fin.ofNat N 1
  have back : offset prev 1 = pos := by simp [prev,offset_eq_add]
  have atRight : Fin.snoc (Fin.init w) (w (Fin.last n)) = w := Fin.snoc_init_self w
  have atLeft : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
  have NZ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have dropLeft (j : Fin 3) (hj : j ≠ 2) (y : Pauli) :
      (d : ℂ) * skew y .Z * entry Q pos (y.combine .Z) w (axis j) = 0 := by
    simpa [hj, atRight, back] using rank_one_transfer size c d s t g Q hc hQ prev 0 j y (w (Fin.last n)) (Fin.init w)
  have minusI : -Complex.I - Complex.I ≠ 0 := by
    intro zero; have eq := congrArg Complex.im zero; norm_num at eq
  have plusI : Complex.I - -Complex.I ≠ 0 := by
    intro zero; have eq := congrArg Complex.im zero; norm_num at eq
  have noX (j : Fin 3) (hj : j ≠ 2) : entry Q pos .X w (axis j) = 0 := by
    have eq := dropLeft j hj .Y
    have unit : Pauli.Y.phase .Z - Pauli.Z.phase .Y ≠ 0 := plusI
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero NZ unit)
  have noY (j : Fin 3) (hj : j ≠ 2) : entry Q pos .Y w (axis j) = 0 := by
    have eq := dropLeft j hj .X
    have unit : Pauli.X.phase .Z - Pauli.Z.phase .X ≠ 0 := minusI
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero NZ unit)
  have xx := noX 0 (by decide)
  have xy := noX 1 (by decide)
  have yx := noY 0 (by decide)
  have yy := noY 1 (by decide)
  change entry Q pos .X w .X = 0 at xx
  change entry Q pos .X w .Y = 0 at xy
  change entry Q pos .Y w .X = 0 at yx
  change entry Q pos .Y w .Y = 0 at yy
  have right (i : Fin 3) (z : Pauli) := rank_one_transfer size c d s t g Q hc hQ pos i 2 (w 0) z (Fin.tail w)
  simp only [atLeft, ↓reduceIte] at right
  have yz : entry Q pos .Y w .Z = 0 := by
    have eq := right 1 .Y
    simpa [axis, skew, Pauli.phase, Pauli.combine, yx, hd, minusI] using eq
  have parallel (z : Pauli) :
      (d : ℂ) * skew z .X * ((c : ℂ) * entry Q pos .X w (z.combine .X) - (d : ℂ) * entry Q pos .Z w (z.combine .X)) +
      (c : ℂ) * skew z .Z * ((c : ℂ) * entry Q pos .X w (z.combine .Z) - (d : ℂ) * entry Q pos .Z w (z.combine .Z)) = 0 := by
    have ex := right 0 z
    have ez := right 2 z
    simp [axis] at ex ez
    linear_combination (c : ℂ) * ex - (d : ℂ) * ez
  have zy : entry Q pos .Z w .Y = 0 := by
    have eq := parallel .Z
    simpa [skew, Pauli.phase, Pauli.combine, xy, plusI, hd] using eq
  have zz : (d : ℂ) * entry Q pos .Z w .Z = (c : ℂ) * (entry Q pos .X w .Z + entry Q pos .Z w .X) := by
    have eq := parallel .Y
    simp only [skew, Pauli.phase, Pauli.combine, sub_neg_eq_add, xx, mul_zero, zero_sub, mul_neg] at eq
    apply (mul_left_injective₀ (mul_ne_zero NZ (show (2 : ℂ) * Complex.I ≠ 0 by norm_num)))
    linear_combination eq
  exact ⟨xx,xy,yx,yy,yz,zy,zz⟩

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
