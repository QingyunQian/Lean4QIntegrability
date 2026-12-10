module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOneOpen

/-- Spin configurations in the eigenbasis of the right exchange axis. -/
abbrev Configuration (m : ℕ) := Fin m → Bool

/-- Flip a single spin in a configuration. -/
def flip {m : ℕ} (x : Configuration m) (i : Fin m) : Configuration m :=
  Function.update x i (!x i)

private theorem propagate {m : ℕ} (s : Bool)
    (H Q : Matrix (Configuration m) (Configuration m) ℂ)
    (comm : H * Q = Q * H)
    (hlocal : ∀ x y i j, x i ≠ y i → x j ≠ y j → i ≠ j → H x y = 0)
    (hop : ∀ x i, (∀ j : Fin m, j.val = i.val + 1 → x j ≠ s) → H (flip x i) x ≠ 0)
    (i : Fin m) (confined : ∀ x, x i ≠ s → ∀ c, Q x c = 0)
    (x : Configuration m) (allowed : ∀ j : Fin m, j.val = i.val + 1 → x j ≠ s)
    (c : Configuration m) : Q x c = 0 := by
  classical
  by_cases xi : x i = s
  · let z := flip x i
    have opposite : z i ≠ s := by
      simp only [z, flip, Function.update_self, xi]
      cases s <;> decide
    have hz : ∀ w, Q z w = 0 := confined z opposite
    have single : (H * Q) z c = H z x * Q x c := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_single x
      · intro w _ ne
        by_cases wi : w i = s
        · obtain ⟨j, diff⟩ := Function.ne_iff.mp ne
          have ji : j ≠ i := by
            rintro rfl
            exact diff (wi.trans xi.symm)
          have zw : z j ≠ w j := by simpa [z, flip, Function.update_of_ne ji] using diff.symm
          rw [hlocal z w i j (fun eq => opposite (eq.trans wi)) zw ji.symm, zero_mul]
        · rw [confined w wi c, mul_zero]
      · simp
    have vanish : (Q * H) z c = 0 := by simp [Matrix.mul_apply, hz]
    rw [comm, vanish] at single
    exact (mul_eq_zero.mp single.symm).resolve_left (hop x i allowed)
  · exact confined x xi c

/-- Unique continuation along an open segment for a one-spin-flip
Hamiltonian. A flip is active when the next spin differs from the pinned spin,
and the terminal flip is always active. No invariant operator has its range in
the pinned first-site sector. The argument works for complex operators. -/
theorem eq_zero_of_pinned_first {m : ℕ} (nonempty : 0 < m) (s : Bool)
    (H Q : Matrix (Configuration m) (Configuration m) ℂ)
    (comm : H * Q = Q * H)
    (hlocal : ∀ x y i j, x i ≠ y i → x j ≠ y j → i ≠ j → H x y = 0)
    (hop : ∀ x i, (∀ j : Fin m, j.val = i.val + 1 → x j ≠ s) → H (flip x i) x ≠ 0)
    (first : ∀ x, x ⟨0, nonempty⟩ ≠ s → ∀ c, Q x c = 0) : Q = 0 := by
  have allPinned : ∀ n (hn : n < m), ∀ x : Configuration m,
      x ⟨n, hn⟩ ≠ s → ∀ c, Q x c = 0 := by
    intro n
    induction n with
    | zero => intro _; exact first
    | succ n ih =>
      intro hn x bad c
      have prev : n < m := by omega
      apply propagate s H Q comm hlocal hop ⟨n, prev⟩ (ih prev) x _ c
      intro j next
      have eq : j = ⟨n + 1, hn⟩ := Fin.ext next
      simpa only [eq] using bad
  ext x c
  have last : m - 1 < m := by omega
  apply propagate s H Q comm hlocal hop ⟨m - 1, last⟩ (allPinned _ last) x _ c
  intro j eq
  change j.val = m - 1 + 1 at eq
  omega

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOneOpen
