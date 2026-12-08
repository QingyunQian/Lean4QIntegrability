module

public import Lean4QIntegrability.Tasks.XXZ.ReshetikhinCondition
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace Lean4QIntegrability.Results.XXZ.ReshetikhinCondition

open Lean4QIntegrability.ReshetikhinCondition

private abbrev pauliPair (a : Pauli) : Op (Fin 2) (Fin 2) :=
  PauliString.toOp (fun _ : Fin 2 => a)

private def density : Op (Fin 2) (Fin 2) :=
  pauliPair .X + pauliPair .Y + pauliPair .Z

private theorem density_isHermitian : density.IsHermitian :=
  ((PauliString.toOp_isHermitian _).add (PauliString.toOp_isHermitian _)).add
    (PauliString.toOp_isHermitian _)

-- Each directed bond, including those on the two-site ring, has distinct sites.
private theorem embed_pauliPair {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (a : Pauli) :
    Op.embed (Chain.shift j hN) (pauliPair a) = Chain.productAt ![a.matrix, a.matrix] j := by
  let e := Chain.shift j hN
  let w : PauliWord N := fun i => if i = j ∨ i = Chain.offset j 1 then a else .I
  have onBond (i : Fin 2) : w (e i) = a := by
    fin_cases i <;> simp [e, w]
  have offBond (i : Fin N) (hi : i ∉ Set.range e) : w i = .I := by
    have h₀ : i ≠ j := fun h => hi ⟨0, by simpa [e] using h.symm⟩
    have h₁ : i ≠ Chain.offset j 1 := fun h => hi ⟨1, by simpa [e] using h.symm⟩
    simp [w, h₀, h₁]
  change Op.embed e (PauliWord.matrix (fun _ => a)) = _
  rw [PauliWord.embed_matrix e _ w onBond offBond]
  simp only [PauliWord.matrix, PauliString.toOp, Chain.productAt, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, Fin.val_zero, Chain.offset_zero,
    Op.site, Op.tensor_mul]
  apply congrArg Op.tensor
  funext i
  have distinct : j ≠ Chain.offset j 1 := by
    simpa [e] using e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  by_cases h₀ : i = j
  · subst i
    simp [w, distinct]
  · by_cases h₁ : i = Chain.offset j 1
    · subst i
      simp [w, distinct.symm]
    · simp [w, h₀, h₁, Pauli.matrix]

private theorem density_generates (p : XXZ.Parameters) (hp : XXZ.xxx p) :
    IsBondDensity (XXZ.periodic.family p) density := by
  have field : ∀ N (j : Fin N), p.h N j = 0 := hp.1
  refine ⟨density_isHermitian, fun N _ h₂ => ?_⟩
  change Chain.translationSum .periodic h₂ density = XXZ.hamiltonian .periodic p N
  simp [Chain.translationSum, density, Op.embed_add, embed_pauliPair, XXZ.hamiltonian,
    field, hp.2, Chain.productSum, Finset.sum_add_distrib, Boundary.starts]

private theorem density_eq_swap :
    density = (2 : ℕ) • swapDensity 2 - 1 := by
  rw [two_nsmul]
  ext s t
  have coordinates (u : Fin 2 → Fin 2) : u = ![u 0, u 1] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨s₀, s₁, rfl⟩ : ∃ a b, s = ![a, b] := ⟨_, _, coordinates s⟩
  obtain ⟨t₀, t₁, rfl⟩ : ∃ a b, t = ![a, b] := ⟨_, _, coordinates t⟩
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases t₀ <;> fin_cases t₁ <;>
    norm_num [density, PauliString.toOp, Pauli.matrix, Fin.prod_univ_two, swapDensity,
      Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply, Complex.I_mul_I]

private theorem density_localIdentity : LocalIdentity density (16 • swapDensity 2) := by
  have scale (e : Fin 2 ↪ Fin 3) (n : ℕ) :
      Op.embed e (n • swapDensity 2) = n • Op.embed e (swapDensity 2) :=
    map_nsmul (Op.embedLinear e) _ _
  have left : leftBond density = 2 • leftBond (swapDensity 2) - 1 := by
    simp only [leftBond, density_eq_swap, Op.embed_sub, Op.embed_one, scale]
  have right : rightBond density = 2 • rightBond (swapDensity 2) - 1 := by
    simp only [rightBond, density_eq_swap, Op.embed_sub, Op.embed_one, scale]
  have swap := swap_localIdentity 2
  rw [LocalIdentity] at swap
  rw [LocalIdentity]
  calc
    _ = 8 • ⁅leftBond (swapDensity 2) + rightBond (swapDensity 2),
        ⁅leftBond (swapDensity 2), rightBond (swapDensity 2)⁆⁆ := by
      rw [left, right]
      simp only [Ring.lie_def]
      noncomm_ring
    _ = _ := by
      rw [swap]
      simp only [leftBond, rightBond, scale, nsmul_sub, smul_smul, Nat.reduceMul]

/-- The zero-field periodic XXX chain satisfies the Reshetikhin condition. -/
public theorem periodicXXX : Tasks.XXZ.ReshetikhinCondition.periodic.xxx := by
  refine ⟨⟨⟨1, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩, ?_, ?_⟩
  · intro p hp
    refine ⟨le_rfl, fun m => ⟨max 1 m, ?_, le_max_right _ _⟩, density, density_generates p hp⟩
    exact le_max_left 1 m
  · exact fun p hp => ⟨density, density_generates p hp, 16 • swapDensity 2, density_localIdentity⟩

end Lean4QIntegrability.Results.XXZ.ReshetikhinCondition
