module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField.Charges

/-! The two oriented mixed bonds YZ and ZY commute separately with the planar string charges.
In Majorana indices YZ uses only the even sublattice. Summing its commutator around the
ring cancels the two surviving translates. ZY follows by adding the first string charge. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
open IsingTransverse Finset

private theorem commute_yz {N n : ℕ} [NeZero N] (hn : 2 ≤ n) (large : n + 3 ≤ N) :
    Commute (orbitSum (loc N (ends 1 .Y .Z) 0)) (orbitSum (chargeAt N n 0)) := by
  let B (s : ℕ) := Complex.I • loc N (ends 1 .Y .Z) s
  have bilB {s : ℕ} (h : s + 1 < N) : B s = bil N (2 * s) (2 * s + 2) :=
    (bil_even_even (d := 1) le_rfl h).symm
  have eA : B 0 = bil N 0 2 := bilB (by omega)
  have eC : chargeAt N n 0 = Complex.I • (bil N 0 (2 * n) + bil N 1 (1 + 2 * n)) := by
    simpa using chargeAt_eq (N := N) (s := 0) (n := n) (by omega) (by omega)
  let E := (Ico 1 (n + 1)).image (fun s => 2 * s)
  have bound : ∀ x ∈ E, x + 2 < 2 * N := by
    intro x hx
    have := mem_evens.mp hx
    omega
  have sumB : ∑ s ∈ Ico 1 (n + 1), B s = ∑ x ∈ E, bil N x (x + 2) := by
    rw [show E = (Ico 1 (n + 1)).image (fun s => 2 * s) from rfl, sum_image (by
      intro i hi j hj eq
      change 2 * i = 2 * j at eq
      omega)]
    exact sum_congr rfl fun s hs => bilB (by have := mem_Ico.mp hs; omega)
  have first : bracket (bil N 0 2) (∑ x ∈ Ico 0 (2 * (N - n)), bil N x (x + 2 * n)) =
      (2 : ℂ) • bil N 0 (2 + 2 * n) - (2 : ℂ) • bil N 2 (2 * n) := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) (fun x hx => by have := mem_Ico.mp hx; omega)]
    simp only [mem_Ico]
    split_ifs <;> first | (exfalso; omega) | simp
  have even : bracket (bil N 0 (2 * n)) (∑ x ∈ E, bil N x (x + 2)) =
      (2 : ℂ) • bil N 0 (2 * n + 2) + (2 : ℂ) • bil N (2 * n - 2) 0 := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) bound]
    simp only [E, mem_evens]
    split_ifs <;> first | (exfalso; omega) | simp
  have odd : bracket (bil N 1 (1 + 2 * n)) (∑ x ∈ E, bil N x (x + 2)) = 0 := by
    rw [bracket_bil_sum _ _ (by omega) (by omega) bound]
    simp only [E, mem_evens]
    split_ifs <;> first | (exfalso; omega) | simp
  have translated : orbitSum (bil N 2 (2 * n)) = orbitSum (bil N 0 (2 * n - 2)) :=
    orbitSum_bil 1 (by omega) (by omega) (by omega) (by omega)
  have reversed : bil N (2 * n - 2) 0 = -bil N 0 (2 * n - 2) :=
    bil_swap (by omega) (by omega) (by omega)
  have move (d : ℕ) : translate d (B 0) = B d := by
    simp [B, translate_loc (by omega : 1 + 1 ≤ N)]
  have total : bracket (orbitSum (B 0)) (orbitSum (chargeAt N n 0)) = 0 := by
    rw [bracket_orbitSum _ _ (q := n + 1) (by omega) (by omega)]
    simp only [move, translate_chargeAt (by omega : n + 1 ≤ N), zero_add]
    rw [← bracket_sum_right, ← bracket_sum_left, show N - (n + 1) + 1 = N - n by omega,
      sum_chargeAt (by omega) (Nat.zero_le _) (by omega), sumB, eA, eC, Nat.mul_zero,
      bracket_skew (∑ x ∈ E, bil N x (x + 2))]
    simp only [bracket_add_left, bracket_smul_left, bracket_smul_right, first, even, odd,
      reversed, show 2 * n + 2 = 2 + 2 * n by omega, map_add, map_sub, map_smul, map_neg, translated, add_zero]
    module
  rw [show B 0 = Complex.I • loc N (ends 1 .Y .Z) 0 from rfl, map_smul, bracket_smul_left] at total
  exact commute_iff_bracket.mpr ((smul_eq_zero.mp total).resolve_left Complex.I_ne_zero)

private theorem mixed_commute {N n : ℕ} [NeZero N] (hn : 2 ≤ n) (large : n + 3 ≤ N)
    (h : n + 1 ≤ N) :
    Commute (orbitSum (loc N (ends 1 .Y .Z) 0)) (axisCharge N n h) ∧
    Commute (orbitSum (loc N (ends 1 .Z .Y) 0)) (axisCharge N n h) := by
  have yz := commute_yz hn large
  rw [← axisCharge_eq_orbitSum h] at yz
  have diff := axisCharge_commute (N := N) (n := 1) (m := n) le_rfl (by omega)
    (by omega) (by omega) h
  rw [axisCharge_eq_orbitSum (by omega : 1 + 1 ≤ N), chargeAt, map_sub] at diff
  exact ⟨yz, by simpa using diff.add_left yz⟩

private theorem bond_split (q : Parameters) (row : ∀ i, q.J 0 i = 0)
    (col : ∀ i, q.J i 0 = 0) (g : ℝ) :
    bondDensity q = bondDensity ⟨Matrix.diagonal ![0, q.J 1 1, q.J 2 2], ![g, 0, 0]⟩ +
      (q.J 1 2 : ℂ) • (ends 1 .Y .Z).matrix + (q.J 2 1 : ℂ) • (ends 1 .Z .Y).matrix := by
  have pair (a b : Pauli) : PauliString.toOp ![a, b] = (ends 1 a b).matrix := by
    apply congrArg PauliString.toOp
    funext i
    fin_cases i <;> rfl
  simp [bondDensity, Fin.sum_univ_three, row, col, Matrix.diagonal, axis, pair]
  abel

/-- All four oriented interactions in the YZ plane commute with the same string
hierarchy when the uniform field lies along X. -/
public theorem axisCharge_commute_planar {N n : ℕ} [NeZero N] (hn : 2 ≤ n)
    (large : n + 3 ≤ N) (h : n + 1 ≤ N) (q : Parameters) (g : ℝ)
    (row : ∀ i, q.J 0 i = 0) (col : ∀ i, q.J i 0 = 0) (field : q.b = ![g, 0, 0]) :
    Commute (hamiltonian .periodic q N) (axisCharge N n h) := by
  have two : 2 ≤ N := by omega
  have dec : hamiltonian .periodic q N =
      hamiltonian .periodic ⟨Matrix.diagonal ![0, q.J 1 1, q.J 2 2], ![g, 0, 0]⟩ N +
      (q.J 1 2 : ℂ) • orbitSum (loc N (ends 1 .Y .Z) 0) +
      (q.J 2 1 : ℂ) • orbitSum (loc N (ends 1 .Z .Y) 0) := by
    rw [← translationSum_matrix two, ← translationSum_matrix two]
    simp only [hamiltonian, two, ↓reduceDIte, bond_split q row col g, field,
      Chain.translationSum, Op.embed_add, Op.embed_smul, sum_add_distrib, smul_sum]
    abel
  obtain ⟨yz, zy⟩ := mixed_commute hn large h
  rw [dec]
  exact ((XYNormalField.axisCharge_commute_xy hn (by omega) h _ _ _).add_left
    (yz.smul_left _)).add_left (zy.smul_left _)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField
