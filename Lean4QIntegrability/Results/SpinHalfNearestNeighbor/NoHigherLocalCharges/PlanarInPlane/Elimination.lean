module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! Elimination of the position-dependent endpoint coefficients of a planar exchange
chain in a field with nonzero in-plane component. The physical range is `n + 3`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

private theorem cancel_projected {P S C : Block} (n : ℕ) (hP : P * P = P) (hS : S * S = S)
    (row : ((n : ℂ) + 1) • C + P * C + C * S = 0) : C = 0 := by
  have bothRow := congrArg (fun M : Block => P * M * S) row
  have leftRow := congrArg (fun M : Block => P * M) row
  have rightRow := congrArg (fun M : Block => M * S) row
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_zero,
    zero_mul, ← Matrix.mul_assoc, hP] at bothRow leftRow rightRow
  have twice : P * C * S * S = P * C * S := by rw [Matrix.mul_assoc (P * C), hS]
  rw [twice] at bothRow
  have both : P * C * S = 0 := by
    have r : ((n : ℂ) + 3) • (P * C * S) = 0 := by
      convert bothRow using 1
      module
    exact (smul_eq_zero.mp r).resolve_left (by exact_mod_cast Nat.succ_ne_zero (n + 2))
  rw [both, add_zero] at leftRow
  have left : P * C = 0 := by
    have r : ((n : ℂ) + 2) • (P * C) = 0 := by
      convert leftRow using 1
      module
    exact (smul_eq_zero.mp r).resolve_left (by exact_mod_cast Nat.succ_ne_zero (n + 1))
  rw [both, add_zero, Matrix.mul_assoc C S S, hS] at rightRow
  have right : C * S = 0 := by
    have r : ((n : ℂ) + 2) • (C * S) = 0 := by
      convert rightRow using 1
      module
    exact (smul_eq_zero.mp r).resolve_left (by exact_mod_cast Nat.succ_ne_zero (n + 1))
  rw [left, right, add_zero, add_zero] at row
  exact (smul_eq_zero.mp row).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

/-- Simultaneous transport of the two ends of a Pauli string. -/
def transport (L R : Blockˣ) (C : Block) : Block := ↑L * C * ↑R⁻¹

private theorem transport_mul (L R : Blockˣ) (A C : Block) :
    transport L R (A * C) = transport L L A * transport L R C := by
  simp [transport, Matrix.mul_assoc]

private theorem transported_idempotent (L : Blockˣ) (P : Block) (n : ℕ) (e : P * P = P) :
    (transport L L)^[n] P * (transport L L)^[n] P = (transport L L)^[n] P := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [← transport_mul, ih]

/-- The first and last projected rows contain the two endpoint corrections. Moving the
one interior `Y` across the window adds a copy of the same top coefficient at each
step. The site map is arbitrary; no invariance of the coefficients is assumed. -/
theorem zero_top_of_projected_rows {Site : Type*} (next : Site → Site) (n : ℕ)
    (L R : Blockˣ) (P S : Block) (hP : P * P = P) (hS : S * S = S) (h : ℂ) (hh : h ≠ 0)
    (C : Site → Block) (D : ℕ → Site → Block)
    (top : ∀ j, transport L R (C (next j)) = C j)
    (first : ∀ j, D 0 j = -(h • (P * C j + C j)))
    (interior : ∀ t < n, ∀ j, D (t + 1) j = transport L R (D t (next j)) - h • C j)
    (last : ∀ j, D n j = h • (C j * S)) : ∀ j, C j = 0 := by
  have sumRows (t : ℕ) (ht : t ≤ n) (j : Site) :
      D t j = -(h • (((transport L L)^[t] P) * C j + ((t : ℂ) + 1) • C j)) := by
    induction t generalizing j with
    | zero => simpa using first j
    | succ t ih =>
      rw [interior t (by omega), ih (by omega)]
      simp only [transport, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_add, Matrix.add_mul]
      have ht' := transport_mul L R ((transport L L)^[t] P) (C (next j))
      rw [top] at ht'
      rw [Function.iterate_succ_apply']
      change ↑L * (((transport L L)^[t] P) * C (next j)) * ↑R⁻¹ =
        transport L L ((transport L L)^[t] P) * C j at ht'
      rw [ht']
      have hj := top j
      unfold transport at hj
      rw [hj, Nat.cast_add, Nat.cast_one]
      module
  intro j
  have e := sumRows n (le_refl n) j
  rw [last] at e
  have combined : h • (((n : ℂ) + 1) • C j + (transport L L)^[n] P * C j + C j * S) = 0 := by
    rw [smul_add, smul_add, e, smul_add]
    abel
  exact cancel_projected n (transported_idempotent L P n hP) hS
    ((smul_eq_zero.mp combined).resolve_left hh)

/-- The raw Pauli rows, before propagating their endpoint corrections. The matrix
`Y` selects the in-plane direction perpendicular to the in-plane field. For range
`n + 3`, the auxiliary blocks at indices zero and `n + 1` are minus the coefficients
of the shorter endpoint strings (with their free index in the selected row or
column). Interior blocks are the coefficients with a single interior `Y`. -/
theorem zero_top_of_pauli_rows {Site : Type*} (next : Site → Site) (onto : Function.Surjective next)
    (n : ℕ) (L R : Blockˣ) (Y : Block) (hY : Y * Y = Y) (h : ℂ) (hh : h ≠ 0)
    (C : Site → Block) (D : ℕ → Site → Block)
    (top : ∀ j, ↑L * C (next j) = C j * ↑R)
    (left : ∀ j, D 0 j * ↑R = -(h • (Y * C j)))
    (right : ∀ j, ↑L * D (n + 1) (next j) = h • (C j * Y))
    (slot : ∀ t ≤ n, ∀ j, ↑L * D t (next j) - D (t + 1) j * ↑R = h • C j) :
    ∀ j, C j = 0 := by
  let P := transport L L Y
  let S := transport R⁻¹ R⁻¹ Y
  have move (j) : transport L R (C (next j)) = C j := by
    simp [transport, top, Matrix.mul_assoc]
  have front (j) : ↑L * D 0 (next j) = -(h • (P * C j)) := by
    calc
      _ = ↑L * (D 0 (next j) * ↑R) * ↑R⁻¹ := by simp [Matrix.mul_assoc]
      _ = -(h • transport L R (Y * C (next j))) := by
        rw [left]
        simp [transport]
      _ = _ := by rw [transport_mul, move]
  have back (j) : D (n + 1) j * ↑R = h • (C j * S) := by
    obtain ⟨i, rfl⟩ := onto j
    calc
      _ = ↑L⁻¹ * (↑L * D (n + 1) (next i)) * ↑R := by simp [← Matrix.mul_assoc]
      _ = h • (↑L⁻¹ * ((C i * ↑R) * ↑R⁻¹ * Y) * ↑R) := by
        rw [right]
        simp [Matrix.mul_assoc]
      _ = _ := by
        rw [← top]
        simp [S, transport, ← Matrix.mul_assoc]
  have pIdem : P * P = P := by unfold P; rw [← transport_mul, hY]
  have sIdem : S * S = S := by unfold S; rw [← transport_mul, hY]
  refine zero_top_of_projected_rows next n L R P S pIdem sIdem h hh C
    (fun t j => D (t + 1) j * ↑R) move ?_ ?_ back
  · intro j
    have e := slot 0 (Nat.zero_le n) j
    rw [front] at e
    rw [smul_add]
    linear_combination (norm := abel) -e
  · intro t ht j
    have e := slot (t + 1) (by omega) j
    simp only [transport, Matrix.mul_assoc, Units.mul_inv, mul_one]
    linear_combination (norm := abel) -e

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
