module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ForwardProjection

import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

/-- Twice the action of the first-site anticommutator divided by two. -/
noncomputable def axisSum {n} (M : PauliWord (n+1) → ℂ) (w : PauliWord (n+1)) : ℂ :=
  ((w 0).phase .Z + Pauli.Z.phase (w 0)) * M (Fin.cons ((w 0).combine .Z) (Fin.tail w))

/-- Quotienting out the left and right active extension axes eliminates every
shorter-span term. The remaining endpoint rotations cancel in the ZX row. -/
theorem edges_reverse {n} (c d s t g : ℝ) (E : EndpointTable (n+1))
    (sh : ∀ u, Shape c d (fun x z => E x u z)) (w : PauliWord (n+1)) :
    (d : ℂ) * edges c d s t g E .Z .X w - (c : ℂ) * edges c d s t g E .X .X w = 0 := by
  have xx (u) := (sh u).xx
  have xy (u) := (sh u).xy
  have yx (u) := (sh u).yx
  have yy (u) := (sh u).yy
  have yz (u) := (sh u).yz
  have zy (u) := (sh u).zy
  have parallel : (d : ℂ)*E .Z w .Z = (c : ℂ)*(E .X w .Z + E .Z w .X) := (sh w).zz
  simp only [edges, L, R, F, skew, Pauli.phase, Pauli.combine,
    xx, xy, yx, yy, yz, zy, mul_zero, zero_mul, zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_mul]
  linear_combination (-(g : ℂ) * (2*Complex.I)) * parallel

theorem edges_anticommutator {n} (c d s t g : ℝ) (E : EndpointTable (n+1))
    (sh : ∀ u, Shape c d (fun x z => E x u z)) (w : PauliWord (n+1)) :
    edges c d s t g E .Y .X w = -Complex.I * (d : ℂ) *
      (axisSum (fun u => E .Z u .X) w + (2*(s : ℂ))*E .Z w .X) := by
  have xx (u) := (sh u).xx
  have xy (u) := (sh u).xy
  have yx (u) := (sh u).yx
  have yy (u) := (sh u).yy
  have yz (u) := (sh u).yz
  have zy (u) := (sh u).zy
  simp only [edges, L, R, F, skew, axisSum, Pauli.phase, Pauli.combine, xx, xy, yx, yy, yz, zy,
    mul_zero, zero_mul, zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Both open-segment equations for the reverse tensor, at each original
starting site and with every interior test word permitted. -/
theorem reverse_equations {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n+3)) (pos : Fin N) (w : PauliWord (n+1)) :
    let M := fun u => entry Q pos .Z u .X
    action (canonical c d s t g) M w = 0 ∧ axisSum M w = (-2*(s : ℂ))*M w := by
  let sh := endpoint_shape size c d s t g hd Q hc hQ pos
  have YX := row_edges size c d s t g Q hc hQ pos .Y .X (by decide) (by decide) w
  have ZX := row_edges size c d s t g Q hc hQ pos .Z .X (by decide) (by decide) w
  have XX := row_edges size c d s t g Q hc hQ pos .X .X (by decide) (by decide) w
  have yx : (fun u : PauliWord (n+1) => entry Q pos .Y u .X) = fun _ => 0 := funext fun u => (sh u).yx
  have xx : (fun u : PauliWord (n+1) => entry Q pos .X u .X) = fun _ => 0 := funext fun u => (sh u).xx
  have nz : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  rw [yx, action_zero, zero_add, edges_anticommutator c d s t g _ sh] at YX
  rw [xx, action_zero, zero_add] at XX
  have none := edges_reverse c d s t g (entry Q pos) sh w
  rw [XX, mul_zero, sub_zero] at none
  rw [(mul_eq_zero.mp none).resolve_left nz, add_zero] at ZX
  refine ⟨ZX, ?_⟩
  have pure := (mul_eq_zero.mp YX).resolve_left (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) nz)
  linear_combination pure

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
