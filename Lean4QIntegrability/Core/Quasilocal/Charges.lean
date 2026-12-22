module

public import Lean4QIntegrability.Core.Quasilocal.Density
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lean4QIntegrability.PhysicalChainFamily
noncomputable section

variable {m n : ℕ} (H : PhysicalChainFamily .periodic)

/-- Fix one real coefficient vector at every allowed length. -/
def realCombination (Q : Fin m → H.OperatorFamily) (v : Fin m → ℝ) : H.OperatorFamily :=
  fun L hL => ∑ a, (v a : ℂ) • Q a L hL

/-- Every nonzero real direction has a finite positive limiting variance per site.
The limit may depend on the direction. -/
def Independent (Q : Fin m → H.OperatorFamily) : Prop :=
  ∀ v : Fin m → ℝ, v ≠ 0 → H.PositiveVariance (H.realCombination Q v)

/-- The count `n` excludes the Hamiltonian. All `n + 1` families are self-adjoint
at every allowed length. Pairwise commutation has one common threshold. -/
def Charges (n : ℕ) : Prop :=
  ∃ Q : Fin (n + 1) → H.OperatorFamily, ∃ B : ℕ,
    (∀ a L hL, (Q a L hL).IsHermitian) ∧
    Q 0 = H.hamiltonian ∧
    (∀ a, H.QL (Q a)) ∧
    (∀ L (hL : L ∈ H.sizes), B ≤ L → ∀ a b, Commute (Q a L hL) (Q b L hL)) ∧
    H.Independent Q

variable {H} {Q : Fin m → H.OperatorFamily}

theorem realCombination_hermitian (herm : ∀ a L hL, (Q a L hL).IsHermitian)
    (v : Fin m → ℝ) (L : ℕ) (hL : L ∈ H.sizes) :
    (H.realCombination Q v L hL).IsHermitian := by
  rw [Matrix.IsHermitian, realCombination, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.conjTranspose_smul, (herm a L hL).eq]
  simp

theorem Independent.positiveVariance (h : H.Independent Q) (a : Fin m) :
    H.PositiveVariance (Q a) := by
  let v : Fin m → ℝ := fun i => if i = a then 1 else 0
  have ne : v ≠ 0 := fun eq => by simpa [v] using congrFun eq a
  have value : H.realCombination Q v = Q a := by
    funext L hL
    simp [realCombination, v]
  rw [← value]
  exact h v ne

theorem Charges.energy (h : H.Charges n) : H.QL H.hamiltonian ∧ H.PositiveVariance H.hamiltonian := by
  obtain ⟨Q, _, _, first, locality, _, independent⟩ := h
  rw [← first]
  exact ⟨locality 0, independent.positiveVariance 0⟩

/-- Restrict the group by one direction. Extend coefficients by a zero in the last
coordinate, so every original variance sequence and its limit are unchanged. -/
theorem Independent.dropLast {Q : Fin (m + 1) → H.OperatorFamily} (h : H.Independent Q) :
    H.Independent (fun a : Fin m => Q a.castSucc) := by
  intro v hv
  let w : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) v 0
  have ne : w ≠ 0 := by
    intro eq
    apply hv
    funext a
    simpa [w] using congrFun eq a.castSucc
  have value : H.realCombination Q w =
      H.realCombination (fun a : Fin m => Q a.castSucc) v := by
    funext L hL
    unfold realCombination
    rw [Fin.sum_univ_castSucc]
    simp [w]
  rw [← value]
  exact h w ne

theorem Charges.dropLast (h : H.Charges (n + 1)) : H.Charges n := by
  obtain ⟨Q, B, herm, first, locality, comm, independent⟩ := h
  exact ⟨fun a => Q a.castSucc, B, fun a => herm a.castSucc, first, fun a => locality a.castSucc,
    fun L hL large a b => comm L hL large a.castSucc b.castSucc, independent.dropLast⟩

theorem Charges.mono (h : H.Charges n) (hmn : m ≤ n) : H.Charges m := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.dropLast

end
end Lean4QIntegrability.PhysicalChainFamily
