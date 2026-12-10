module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.SpinBasis

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open RankOneOpen

private theorem next_sum {n} (f : Fin (n + 1) → ℂ) (y : Configuration (n + 1)) :
    (∑ i : Fin n, f i.castSucc * (spinSign (y i.succ) : ℂ)) =
    ∑ i : Fin (n + 1), f i * (nextSign y i : ℂ) := by
  rw [Fin.sum_univ_castSucc]
  have noNext : nextSign y (Fin.last n) = 0 := by simp [nextSign]
  have hasNext (i : Fin n) : nextSign y i.castSucc = spinSign (y i.succ) :=
    dite_eq_left i.succ.isLt
  simp only [hasNext, noNext, Complex.ofReal_zero, mul_zero, add_zero]

private theorem canonical_segment {n} (c d s t g : ℝ) :
    nativeSegment (n := n) (canonical c d s t g) =
      ((d : ℂ) • (∑ i : Fin n, (placed i.castSucc (![.X, .Z] : PauliWord 2)).matrix) +
       (c : ℂ) • (∑ i : Fin n, (placed i.castSucc (![.Z, .Z] : PauliWord 2)).matrix)) +
      ((((s*d : ℝ) : ℂ) • ∑ i : Fin (n + 1), (placed i (![.X] : PauliWord 1)).matrix) +
       (((-g : ℝ) : ℂ) • ∑ i : Fin (n + 1), (placed i (![.Y] : PauliWord 1)).matrix) +
       (((s*c + t : ℝ) : ℂ) • ∑ i : Fin (n + 1), (placed i (![.Z] : PauliWord 1)).matrix)) := by
  simp [nativeSegment, canonical, axis, Fin.sum_univ_three, -Complex.ofReal_mul, -Complex.ofReal_add]

/-- The project Pauli tensor expansion equals the explicit one-spin-flip
Hamiltonian in the right-axis eigenbasis, including its diagonal and the
missing bond at the last site. -/
theorem native_in_spin_basis {n} (c d s t g : ℝ) :
    spinBasis (n + 1) (nativeSegment (n := n) (canonical c d s t g)) = openHamiltonian s t g c d := by
  classical
  ext x y
  let X (i : Fin (n + 1)) : ℂ := if x=RankOneOpen.flip y i then 1 else 0
  let Y (i : Fin (n + 1)) : ℂ := if x=RankOneOpen.flip y i then (spinSign (y i) : ℂ)*Complex.I else 0
  let Z (i : Fin (n + 1)) : ℂ := if x=y then (spinSign (y i) : ℂ) else 0
  have zs (i : Fin (n + 1)) : spinBasis (n + 1) (placed i (![.Z] : PauliWord 1)).matrix x y = Z i := by
    rw [z_site]
    by_cases eq : x=y <;> simp [Z, RankOneOpen.axis, eq]
  have lhs := congrArg (fun A => spinBasis (n + 1) A x y) (canonical_segment (n := n) c d s t g)
  simp only [map_add, map_smul, map_sum, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, bond_z_entry, x_site, y_site, zs] at lhs
  change _ = (d : ℂ) * (∑ i : Fin n, X i.castSucc * (spinSign (y i.succ) : ℂ)) +
      (c : ℂ) * (∑ i : Fin n, Z i.castSucc * (spinSign (y i.succ) : ℂ)) +
    (((s*d : ℝ) : ℂ) * (∑ i, X i) + ((-g : ℝ) : ℂ) * (∑ i, Y i) +
      ((s*c + t : ℝ) : ℂ) * ∑ i, Z i) at lhs
  rw [lhs, next_sum X y, next_sum Z y]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  by_cases eq : x=y
  · subst x
    rw [openHamiltonian, ite_eq_left rfl, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    have diff : y ≠ RankOneOpen.flip y i := by
      intro h; have val := congrFun h i; simp [RankOneOpen.flip] at val
    simp [X,Y,Z,diff]
    ring
  · rw [openHamiltonian, ite_eq_right eq]
    apply Finset.sum_congr rfl
    intro i _
    simp only [X, Y, Z, ite_eq_right eq, mul_zero, zero_mul, add_zero]
    by_cases same : x = RankOneOpen.flip y i
    · simp [amplitude, same]; ring
    · simp [same]

/-- The surviving reverse coefficient vanishes at every site and for every
interior word once the first-axis field component is nonzero. -/
theorem reverse_zero {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos : Fin N) (w : PauliWord (n + 1)) :
    entry Q pos .Z w .X = 0 := by
  let M := synthesize (fun u : PauliWord (n + 1) => entry Q pos .Z u .X)
  have both := native_reverse size c d s t g hd Q hc hQ pos
  have comm := congrArg (spinBasis (n + 1)) both.1
  have bound := congrArg (spinBasis (n + 1)) both.2
  simp only [map_mul, native_in_spin_basis] at comm
  simp only [map_add, map_mul, map_smul, first_axis] at bound
  have none := eq_zero_of_open_equations (m := n + 1) (Nat.succ_pos n) s t g c d hs hd (spinBasis (n + 1) M) comm bound
  have original : M = 0 := (spinBasis (n + 1)).injective (by simpa only [map_zero] using none)
  have eq := congrArg w.coeff original
  simpa only [M, coeff_synthesize, PauliWord.coeff_zero] using eq

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
