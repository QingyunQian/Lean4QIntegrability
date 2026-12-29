module

public import Lean4QIntegrability.Tasks.RydbergBlockade4.CompressedLocalConservedQuantityHierarchy
import Lean4QIntegrability.Models.RydbergBlockade4.Lemmas

/-! Exact ranges for the diagonal Rydberg chain. On four legal configurations, the
mixed difference of diagonal entries detects a product of endpoint occupations.
This tests all representatives of a physical operator, including sums of blocks
that do not preserve the blockade before compression. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.CompressedLocalConservedQuantityHierarchy

open Lean4QIntegrability.RydbergBlockade4
open Lean4QIntegrability.CompressedLocalConservedQuantityHierarchy (Available Satisfies)
open Blockade (Basis Bits Phys)

noncomputable section

private theorem rangeBound (p : Parameters) :
    Locality.EventualRange (family p).sizes (family p).withinRange 4 :=
  ⟨6, fun _ hL _ => hamiltonian_mem_localSpace p hL⟩

private theorem scope (p : Parameters) : (family p).toPhysical.LocalChargeScope := by
  apply ((family p).toPhysical_localChargeScope).mpr
  exact ⟨fun m => ⟨max 6 m, Nat.le_max_left 6 m, Nat.le_max_right 6 m⟩,
    fun _ hL => hamiltonian_isHermitian p hL, 4, rangeBound p⟩

variable {L d : ℕ}

private theorem offset_cases (j : Fin L) {a : ℕ} (ha : a < L) :
    (Chain.offset j a).val = j.val + a ∨ (Chain.offset j a).val + L = j.val + a := by
  rw [Chain.offset_val]
  by_cases h : j.val + a < L
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The sites with labels 0 and d can be occupied independently on this ring. -/
private def probe (hd : 2 ≤ d) (hL : 2 * (d + 1) ≤ L) (x y : Fin 2) : Basis .periodic L := by
  refine ⟨fun i => if i.val = 0 then x else if i.val = d then y else 0, ?_⟩
  intro i _
  have h := offset_cases i (show 1 < L by omega)
  by_cases hi : i.val = 0 ∨ i.val = d
  · right
    simp only [ite_eq_right (show (Chain.offset i 1).val ≠ 0 by omega),
      ite_eq_right (show (Chain.offset i 1).val ≠ d by omega)]
  · left
    simp only [ite_eq_right (show i.val ≠ 0 by omega), ite_eq_right (show i.val ≠ d by omega)]

/-- A block of at most d sites misses at least one endpoint, even across the seam. -/
private theorem misses_endpoint (hL : 2 * (d + 1) ≤ L) {m : ℕ} (hm : m ≤ d)
    (j : Fin L) (h : m ≤ L) :
    (∀ a, (Chain.shift j h a).val ≠ 0) ∨ (∀ a, (Chain.shift j h a).val ≠ d) := by
  simp only [Chain.shift_apply]
  by_cases hz : ∃ a : Fin m, (Chain.offset j a.val).val = 0
  · obtain ⟨a, ha⟩ := hz
    right
    intro b hb
    have wa := offset_cases j (show a.val < L by omega)
    have wb := offset_cases j (show b.val < L by omega)
    omega
  · exact Or.inl (not_exists.mp hz)

/-- Vanishing mixed difference is linear, so checking a single block suffices. -/
private theorem mixed_eq (hd : 2 ≤ d) (hL : 2 * (d + 1) ≤ L)
    {Q : Phys .periodic L} (hQ : Q ∈ Blockade.localSpace .periodic L d) :
    let w := probe hd hL
    Q (w 1 1) (w 1 1) + Q (w 0 0) (w 0 0) = Q (w 1 0) (w 1 0) + Q (w 0 1) (w 0 1) := by
  intro w
  obtain ⟨A, hA, rfl⟩ := hQ
  simp only [Blockade.compress_apply]
  induction hA using Submodule.span_induction with
  | mem A hA =>
    rcases hA with hA | ⟨m, h, hm, j, _, B, rfl⟩
    · obtain rfl : A = 1 := hA
      simp
    · simp only [Op.embed_apply, implies_true, ↓reduceIte]
      rcases misses_endpoint hL hm j h with hz | hd'
      · have eq (y : Fin 2) :
            (w 1 y).val ∘ Chain.shift j h = (w 0 y).val ∘ Chain.shift j h := by
          funext a
          simp only [w, probe, Function.comp_apply, ite_eq_right (hz a)]
        rw [eq, eq, add_comm]
      · have eq (x : Fin 2) :
            (w x 1).val ∘ Chain.shift j h = (w x 0).val ∘ Chain.shift j h := by
          funext a
          simp only [w, probe, Function.comp_apply, ite_eq_right (hd' a)]
        rw [eq, eq]
  | zero => rfl
  | add A B _ _ ha hb =>
    simp only [Matrix.add_apply]
    rw [add_add_add_comm, ha, hb, add_add_add_comm]
  | smul c A _ ha => simp only [Matrix.smul_apply, ← smul_add, ha]

/-- Joint occupation of sites 0 and d in the legal bit-string basis. -/
private def pair (h : d + 1 ≤ L) : Phys .periodic L :=
  Matrix.diagonal fun w =>
    if w.val ⟨0, by omega⟩ = 1 ∧ w.val ⟨d, h⟩ = 1 then 1 else 0

private theorem pair_mem (h : d + 1 ≤ L) :
    pair h ∈ Blockade.localSpace .periodic L (d + 1) := by
  let j : Fin L := ⟨0, by omega⟩
  let f (x : Bits (d + 1)) : ℂ := if x 0 = 1 ∧ x (Fin.last d) = 1 then 1 else 0
  have hj : j ∈ Boundary.periodic.starts L (d + 1) := Finset.mem_univ _
  refine ⟨_, Chain.embed_shift_mem_rangeLE h le_rfl hj (Matrix.diagonal f), ?_⟩
  ext x y
  rw [Blockade.compress_apply, Op.embed_apply, pair, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases he : x = y
  · subst y
    have first : Chain.shift j h 0 = j := Fin.ext (by simp [j])
    have last : Chain.shift j h (Fin.last d) = ⟨d, h⟩ :=
      Fin.ext (by simp [j, Nat.mod_eq_of_lt (show d < L from h)])
    simp [f, first, last, show (⟨0, by omega⟩ : Fin L) = j from rfl]
  rw [ite_eq_right he]
  split
  · rename_i off
    apply ite_eq_right
    intro on
    apply he
    apply Subtype.ext
    funext i
    by_cases hi : ∃ a, Chain.shift j h a = i
    · obtain ⟨a, rfl⟩ := hi
      exact congrFun on a
    · exact off i (not_exists.mp hi)
  · rfl

private theorem pair_not_mem (hd : 2 ≤ d) (hL : 2 * (d + 1) ≤ L) :
    pair (show d + 1 ≤ L by omega) ∉ Blockade.localSpace .periodic L d := by
  intro h
  have e := mixed_eq hd hL h
  simp [pair, probe, show d ≠ 0 by omega] at e

private theorem pair_hermitian (h : d + 1 ≤ L) : (pair h).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext x
  simp

private theorem hierarchy {p : Parameters} (hp : diagonal p) : Satisfies (family p).toPhysical := by
  obtain ⟨r, hr, _⟩ := (scope p).existsUnique_range
  have hr4 : r ≤ 4 := hr.2 (((family p).toPhysical_eventualRange 4).mpr (rangeBound p))
  refine ⟨r, hr, fun a => a + 4, fun a => 2 * (a + 4), Nat.lt_succ_of_le hr4,
    fun a _ => ⟨Nat.lt_succ_self (a + 4), le_rfl⟩, ?_⟩
  intro L hL
  have fit (a : Available (fun i => 2 * (i + 4)) L) : a.val + 3 + 1 ≤ L :=
    le_trans (show a.val + 4 ≤ 2 * (a.val + 4) by omega) a.property.2
  refine ⟨fun a => pair (fit a), ?_, ?_⟩
  · intro a
    refine ⟨pair_hermitian (fit a), ?_, ?_⟩
    · refine ⟨Nat.succ_pos _, ?_, ?_⟩
      · rw [PhysicalChainFamily.locality_space, (family p).toPhysical_localSpace L hL]
        exact pair_mem (fit a)
      · rw [PhysicalChainFamily.locality_space, (family p).toPhysical_localSpace L hL]
        exact pair_not_mem (d := a.val + 3) (by omega) a.property.2
    · change Commute (hamiltonian p L hL) (pair (fit a))
      rw [← (hamiltonian_isDiag hp hL).diagonal_diag]
      exact Matrix.commute_diagonal _ _
  · intro a c
    exact Matrix.commute_diagonal _ _

/-- The entire diagonal subdomain admits a commuting hierarchy starting at range five. -/
public theorem periodicDiagonal :
    Tasks.RydbergBlockade4.CompressedLocalConservedQuantityHierarchy.periodic.diagonal where
  nonempty := ⟨⟨0, 0, 0, 0, 0, 0⟩, rfl, rfl, rfl⟩
  applicable p _ := scope p
  satisfies _ hp := hierarchy hp

end
end Lean4QIntegrability.Results.RydbergBlockade4.CompressedLocalConservedQuantityHierarchy
