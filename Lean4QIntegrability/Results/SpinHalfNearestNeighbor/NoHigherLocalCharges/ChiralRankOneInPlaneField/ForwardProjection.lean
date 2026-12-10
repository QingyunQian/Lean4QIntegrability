module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.CanonicalRows
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)

/-- Endpoint part of the normalized exchange and the full field. -/
noncomputable def edges {n} (c d s t g : ℝ) (E : EndpointTable (n+1)) (x y : Pauli) (w : PauliWord (n+1)) : ℂ :=
  ((d : ℂ) * (L E x y w .X .Z + R E x y w .X .Z) +
    (c : ℂ) * (L E x y w .Z .Z + R E x y w .Z .Z)) +
  (((s*d : ℝ) : ℂ) * F E x y w .X + ((-g : ℝ) : ℂ) * F E x y w .Y +
    ((s*c+t : ℝ) : ℂ) * F E x y w .Z)

theorem row_edges {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n+3)) (pos : Fin N) (x y : Pauli)
    (hx : x ≠ .I) (hy : y ≠ .I) (w : PauliWord (n+1)) :
    action (canonical c d s t g) (fun u => entry Q pos x u y) w +
      edges c d s t g (entry Q pos) x y w = 0 := by
  simpa only [edges, add_assoc] using canonical_row size c d s t g Q hc hQ pos x y hx hy w

private theorem shapeXY {n} {c d : ℝ} {E : EndpointTable (n+1)}
    (sh : ∀ u, Shape c d (fun x z => E x u z)) (u : PauliWord (n+1)) :
    E .X u .X = 0 ∧ E .X u .Y = 0 ∧ E .Y u .X = 0 ∧ E .Y u .Y = 0 ∧ E .Y u .Z = 0 ∧ E .Z u .Y = 0 :=
  ⟨(sh u).xx, (sh u).xy, (sh u).yx, (sh u).yy, (sh u).yz, (sh u).zy⟩

/-- The X...Y row determines a shorter-span coefficient from the forward amplitude. -/
theorem edges_xy {n} (c d s t g : ℝ) (E : EndpointTable (n+1))
    (sh : ∀ u, Shape c d (fun x z => E x u z)) (w : PauliWord (n+1))
    (leftY : w 0 = .Y) :
    edges c d s t g E .X .Y w =
      (d : ℂ) * (2*Complex.I) * (E .I (Fin.cons .X (Fin.tail w)) .Y - (s : ℂ) * E .X w .Z) := by
  have xx (u) := (shapeXY sh u).1
  have yy (u) := (sh u).yy
  have xy (u) := (sh u).xy
  have zy (u) := (sh u).zy
  have yz (u) := (sh u).yz
  simp only [edges, L, R, F, skew, leftY, Pauli.phase, Pauli.combine,
    xx, yy, xy, zy, yz, mul_zero, zero_mul, zero_add, add_zero, Complex.ofReal_mul]
  ring

/-- Contract the right endpoint with dZ-cX and the left endpoint with X.
All upper-span reverse terms cancel. The surviving endpoint terms have one
identity endpoint and so depend only on shorter-span coefficients. -/
theorem edges_forward {n} (c d s t g : ℝ) (E : EndpointTable (n+1))
    (sh : ∀ u, Shape c d (fun x z => E x u z)) (w : PauliWord (n+1)) :
    (d : ℂ) * edges c d s t g E .X .Z w - (c : ℂ) * edges c d s t g E .X .X w =
      (d : ℂ) * (skew (w 0) .Z *
       ((d : ℂ) * E .I (Fin.cons ((w 0).combine .Z) (Fin.tail w)) .Z -
        (c : ℂ) * E .I (Fin.cons ((w 0).combine .Z) (Fin.tail w)) .X) +
       (d : ℂ) * skew (w (Fin.last n)) .X *
        E .X (Fin.snoc (Fin.init w) ((w (Fin.last n)).combine .X)) .I +
       (c : ℂ) * skew (w (Fin.last n)) .Z *
        E .X (Fin.snoc (Fin.init w) ((w (Fin.last n)).combine .Z)) .I) := by
  have xx (u) := (shapeXY sh u).1
  have xy (u) := (sh u).xy
  have yx (u) := (sh u).yx
  have yy (u) := (sh u).yy
  have yz (u) := (sh u).yz
  have zy (u) := (sh u).zy
  have parallel : (d : ℂ)*E .Z w .Z = (c : ℂ)*(E .X w .Z + E .Z w .X) := (sh w).zz
  simp only [edges, L, R, F, skew, Pauli.phase, Pauli.combine,
    xx, xy, yx, yy, yz, zy, mul_zero, zero_mul, zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_mul]
  linear_combination (-(g : ℂ) * (2*Complex.I)) * parallel

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
