module

public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Basic
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Lean4QIntegrability.ReshetikhinCondition

variable {d : ℕ}

theorem of_commuting {H : ChainFamily .periodic} {h : Op (Fin H.dim) (Fin 2)}
    (gen : IsBondDensity H h) (comm : Commute (leftBond h) (rightBond h)) :
    criterion.property H := by
  refine ⟨h, gen, 0, ?_⟩
  rw [LocalIdentity, comm.lie_eq]
  simp [Ring.lie_def, leftBond, rightBond]

/-- On three sites the left bond leaves the last site unchanged. -/
theorem leftBond_apply (A : Op (Fin d) (Fin 2)) (s t : Fin 3 → Fin d) :
    leftBond A s t = if s 2 = t 2 then A ![s 0, s 1] ![t 0, t 1] else 0 := by
  have off : (∀ i, (∀ a, Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) a ≠ i) → s i = t i) ↔
      s 2 = t 2 := by
    constructor
    · exact fun h => h 2 (by decide)
    · intro h i hi
      fin_cases i
      · exact absurd rfl (hi 0)
      · exact absurd rfl (hi 1)
      · exact h
  have on (u : Fin 3 → Fin d) : u ∘ Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) = ![u 0, u 1] := by
    funext a
    fin_cases a <;> rfl
  rw [leftBond, Op.embed_apply, on, on]
  simp only [off]

/-- On three sites the right bond leaves the first site unchanged. -/
theorem rightBond_apply (A : Op (Fin d) (Fin 2)) (s t : Fin 3 → Fin d) :
    rightBond A s t = if s 0 = t 0 then A ![s 1, s 2] ![t 1, t 2] else 0 := by
  have off : (∀ i, (∀ a, Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) a ≠ i) → s i = t i) ↔
      s 0 = t 0 := by
    constructor
    · exact fun h => h 0 (by decide)
    · intro h i hi
      fin_cases i
      · exact h
      · exact absurd rfl (hi 0)
      · exact absurd rfl (hi 1)
  have on (u : Fin 3 → Fin d) : u ∘ Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) = ![u 1, u 2] := by
    funext a
    fin_cases a <;> rfl
  rw [rightBond, Op.embed_apply, on, on]
  simp only [off]

/-- Exchange the two tensor factors of the bond space. -/
def swapDensity (d : ℕ) : Op (Fin d) (Fin 2) :=
  Matrix.of fun s t => if s 1 = t 0 ∧ s 0 = t 1 then 1 else 0

private abbrev swapSites (d : ℕ) (i j : Fin 3) :=
  (Equiv.swap i j).arrowCongr (Equiv.refl (Fin d))

private theorem leftBond_swap :
    leftBond (swapDensity d) = (swapSites d 0 1).toPEquiv.toMatrix := by
  ext s t
  have key : swapSites d 0 1 s = t ↔ s 2 = t 2 ∧ s 1 = t 0 ∧ s 0 = t 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h₂, h₁, h₀⟩
      funext k
      fin_cases k
      · exact h₁
      · exact h₀
      · exact h₂
  simp only [leftBond_apply, swapDensity, Matrix.of_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_some_iff, key, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h₂ : s 2 = t 2 <;> by_cases h₁ : s 1 = t 0 <;> by_cases h₀ : s 0 = t 1 <;>
    simp [h₂, h₁, h₀]

private theorem rightBond_swap :
    rightBond (swapDensity d) = (swapSites d 1 2).toPEquiv.toMatrix := by
  ext s t
  have key : swapSites d 1 2 s = t ↔ s 0 = t 0 ∧ s 2 = t 1 ∧ s 1 = t 2 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h₀, h₂, h₁⟩
      funext k
      fin_cases k
      · exact h₀
      · exact h₂
      · exact h₁
  simp only [rightBond_apply, swapDensity, Matrix.of_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_some_iff, key, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h₀ : s 0 = t 0 <;> by_cases h₂ : s 2 = t 1 <;> by_cases h₁ : s 1 = t 2 <;>
    simp [h₀, h₂, h₁]

private theorem braid_double_commutator {R : Type*} [Ring R] (a b : R)
    (aa : a * a = 1) (bb : b * b = 1) (braid : a * b * a = b * a * b) :
    ⁅a + b, ⁅a, b⁆⁆ = (b + b) - (a + a) := by
  rw [Ring.lie_def, Ring.lie_def]
  calc
    _ = (a * a) * b + b * (a * a) - (b * b) * a - a * (b * b) +
        ((b * a * b - a * b * a) + (b * a * b - a * b * a)) := by noncomm_ring
    _ = _ := by simp [aa, bb, braid]; abel

theorem swap_localIdentity (d : ℕ) :
    LocalIdentity (swapDensity d) (2 • swapDensity d) := by
  have square (i j : Fin 3) :
      (swapSites d i j).toPEquiv.toMatrix * (swapSites d i j).toPEquiv.toMatrix =
        (1 : Op (Fin d) (Fin 3)) := by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    have inv : (swapSites d i j).trans (swapSites d i j) = Equiv.refl _ := by
      apply Equiv.ext
      intro s
      funext k
      change s ((Equiv.swap i j) ((Equiv.swap i j) k)) = s k
      rw [Equiv.swap_apply_self]
    simp [inv]
  have braid : leftBond (swapDensity d) * rightBond (swapDensity d) * leftBond (swapDensity d) =
      rightBond (swapDensity d) * leftBond (swapDensity d) * rightBond (swapDensity d) := by
    simp only [leftBond_swap, rightBond_swap, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    congr 2
    ext s k
    fin_cases k <;> rfl
  have twice (e : Fin 2 ↪ Fin 3) :
      Op.embed e (2 • swapDensity d) = Op.embed e (swapDensity d) + Op.embed e (swapDensity d) := by
    rw [two_nsmul, Op.embed_add]
  rw [LocalIdentity, braid_double_commutator _ _ (leftBond_swap ▸ square 0 1)
    (rightBond_swap ▸ square 1 2) braid]
  simp only [leftBond, rightBond, twice]

theorem of_swap {H : ChainFamily .periodic} (gen : IsBondDensity H (swapDensity H.dim)) :
    criterion.property H :=
  ⟨_, gen, _, swap_localIdentity H.dim⟩

/-- Zero at even sizes and the size times the identity at odd sizes. -/
noncomputable def alternatingFamily (d : ℕ) : ChainFamily .periodic where
  dim := d
  sizes := {N | 2 ≤ N}
  positive _ hN := Nat.lt_of_lt_of_le (by decide : 0 < 2) hN
  hamiltonian N _ := if Even N then 0 else (N : ℂ) • 1

theorem alternating_outside (d : ℕ) (hd : 2 ≤ d) : ¬ criterion.applicable (alternatingFamily d) := by
  rintro ⟨_, _, h, _, gen⟩
  change Op (Fin d) (Fin 2) at h
  change ∀ N (_ : 2 ≤ N) (hn : 2 ≤ N), Chain.translationSum .periodic hn h =
    (if Even N then 0 else (N : ℂ) • (1 : Op (Fin d) (Fin N))) at gen
  let x : Fin d := ⟨0, by omega⟩
  have diagonal {N : ℕ} (hN : 2 ≤ N) :
      Chain.translationSum .periodic hN h (fun _ => x) (fun _ => x) =
        N * h (fun _ => x) (fun _ => x) := by
    unfold Chain.translationSum
    rw [Matrix.sum_apply]
    simp [Boundary.starts, Op.embed_apply, Function.comp_def, nsmul_eq_mul]
  have atSize (N : ℕ) (hN : 2 ≤ N) := congrFun₂ (gen N hN hN) (fun _ => x) (fun _ => x)
  have even := atSize 2 (by decide)
  have odd := atSize 3 (by decide)
  rw [diagonal] at even odd
  norm_num [show ¬ Even 3 by decide, Matrix.smul_apply, Matrix.one_apply] at even odd
  rw [even] at odd
  norm_num at odd

end Lean4QIntegrability.ReshetikhinCondition
