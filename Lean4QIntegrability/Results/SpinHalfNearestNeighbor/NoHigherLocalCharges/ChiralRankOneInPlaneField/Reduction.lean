module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ParameterFrame

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
open scoped Matrix

private theorem hamiltonian_scaled (p : Parameters) (bc : Boundary) (N : ℕ) (r : ℝ) :
    hamiltonian bc (scaled r p) N = (r : ℂ) • hamiltonian bc p N := by
  have bond : bondDensity (scaled r p) = (r : ℂ) • bondDensity p := by
    simp only [bondDensity, scaled, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Finset.smul_sum, smul_smul]
  unfold hamiltonian
  rw [smul_add]
  have field (i : Fin 3) : ((scaled r p).b i : ℂ) = (r : ℂ) * (p.b i : ℂ) := Complex.ofReal_mul _ _
  split <;> simp only [bond, Chain.translationSum, field, Finset.smul_sum, Op.embed_smul, smul_smul, smul_zero]

private def swapFrame (c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-c, 0, d; 0, -1, 0; d, 0, c]

private theorem swap_orth {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1) :
    (swapFrame c d).transpose * swapFrame c d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapFrame, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

private theorem swap_hand {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1) :
    (swapFrame c d).col 1 = crossProduct ((swapFrame c d).col 2) ((swapFrame c d).col 0) := by
  funext i
  fin_cases i <;> simp [swapFrame, Matrix.col, cross_apply]
  nlinarith

private theorem swap_parameters (c d s t g : ℝ) (unit : c ^ 2 + d ^ 2 = 1) :
    SpinFrame.coordinates (Reflection.reversed (canonical c d s t g)) (swapFrame c d) =
      canonical c d t s (-g) := by
  unfold SpinFrame.coordinates
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Reflection.reversed, canonical, swapFrame, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf
    · linear_combination d * unit
    · linear_combination c * unit
  · funext i
    fin_cases i <;> simp [Reflection.reversed, canonical, swapFrame, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring_nf
    linear_combination s * unit

/-- Descend a range bound established after an oriented change of the spin basis. -/
private theorem range_of_frame {N k l : ℕ} (p : Parameters) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (orth : O.transpose * O = 1) (hand : O.col 1 = crossProduct (O.col 2) (O.col 0))
    (low : ∀ Q, Chain.IsLocalCharge .periodic k (hamiltonian .periodic (SpinFrame.coordinates p O) N) Q →
      Q ∈ Chain.rangeLE (Fin 2) .periodic N l)
    (Q : Op (Fin 2) (Fin N)) (hQ : Chain.IsLocalCharge .periodic k (hamiltonian .periodic p N) Q) :
    Q ∈ Chain.rangeLE (Fin 2) .periodic N l := by
  obtain ⟨S, T, inv, form⟩ := SpinFrame.hamiltonian_in_frame p O orth hand
  have moved := IsingMixed.isLocalCharge_conj inv hQ
  rw [form .periodic N] at moved
  have back := IsingMixed.conj_mem_rangeLE (mul_eq_one_comm.mp inv) (low _ moved)
  rwa [IsingMixed.conj_conj inv Q] at back

/-- A proof for a nonzero left-axis field coefficient suffices for the entire rank-one
domain. Reflection handles a field with only a right-axis planar component. -/
theorem range_of_canonical {N k l : ℕ} (room : 2 ≤ N)
    (low : ∀ c d s t g : ℝ, c^2 + d^2 = 1 → 0 < d → s ≠ 0 → ∀ Q,
      Chain.IsLocalCharge .periodic k (hamiltonian .periodic (canonical c d s t g) N) Q →
      Q ∈ Chain.rangeLE (Fin 2) .periodic N l)
    (p : Parameters) (hp : chiralRankOneInPlaneField p) (Q : Op (Fin 2) (Fin N))
    (hQ : Chain.IsLocalCharge .periodic k (hamiltonian .periodic p N) Q) :
    Q ∈ Chain.rangeLE (Fin 2) .periodic N l := by
  obtain ⟨O,c,d,s,t,g,r,orth,hand,unit,hd,hr,planar,form⟩ := rank_one_frame p hp
  apply range_of_frame p O orth hand _ Q hQ
  intro P charge
  rw [form, hamiltonian_scaled] at charge
  have unscaled := charge.2.smul_left ((r : ℂ)⁻¹)
  have nonzero : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [smul_smul, inv_mul_cancel₀ nonzero, one_smul] at unscaled
  have physical : Chain.IsLocalCharge .periodic k (hamiltonian .periodic (canonical c d s t g) N) P :=
    ⟨charge.1, unscaled⟩
  rcases planar with hs | ht
  · exact low c d s t g unit hd hs P physical
  · let : NeZero N := ⟨by omega⟩
    have rev := Reflection.reflected_charge room _ physical
    have drop := range_of_frame (Reflection.reversed (canonical c d s t g)) (swapFrame c d)
      (swap_orth unit) (swap_hand unit) (l := l) (by
        rw [swap_parameters c d s t g unit]
        exact low c d t s (-g) unit hd ht) _ rev
    have back := Reflection.reflected_local drop
    rwa [Reflection.reflected_twice P] at back

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
