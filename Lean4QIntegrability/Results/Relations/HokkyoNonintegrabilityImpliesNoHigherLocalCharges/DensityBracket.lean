module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Algebra.BigOperators.Fin

/-! Exact decomposition of the commutator with the Hamiltonian into its two
end extensions and the internal bonds of each density. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Subwindow (within embed_within)
open Chain (shift offset)
open Results.XXZ.NoHigherLocalCharges.ZeroField (embed_lie commute_embed_of_disjoint)
attribute [local instance] LieRing.ofAssociativeRing

variable {d n N : ℕ}

noncomputable def growLeft (h : Op (Fin d) (Fin 2)) (A : Op (Fin d) (Fin (n + 1))) :
    Op (Fin d) (Fin (n + 2)) :=
  ⁅Op.embed (within 0 (by omega : 0 + 2 ≤ n + 2)) h, Op.embed (within 1 (by omega : 1 + (n + 1) ≤ n + 2)) A⁆

noncomputable def growRight (h : Op (Fin d) (Fin 2)) (A : Op (Fin d) (Fin (n + 1))) :
    Op (Fin d) (Fin (n + 2)) :=
  ⁅Op.embed (within 0 (by omega : 0 + (n + 1) ≤ n + 2)) A, Op.embed (within n (by omega : n + 2 ≤ n + 2)) h⁆

noncomputable def internalBracket (h : Op (Fin d) (Fin 2)) (A : Op (Fin d) (Fin (n + 1))) :
    Op (Fin d) (Fin (n + 1)) :=
  ∑ a : Fin n, ⁅Op.embed (within a.val (by omega : a.val + 2 ≤ n + 1)) h, A⁆

private theorem commutator_at (room : n + 2 ≤ N) (p : Fin N)
    (h : Op (Fin d) (Fin 2)) (A : Op (Fin d) (Fin (n + 1))) :
    let j := offset p 1
    let small : n + 1 ≤ N := by omega
    let H := Chain.translationSum .periodic (by omega : 2 ≤ N) h
    ⁅H, Op.embed (shift j small) A⁆ =
      Op.embed (shift p room) (growLeft h A) - Op.embed (shift j room) (growRight h A) +
        Op.embed (shift j small) (internalBracket h A) := by
  intro j small H
  classical
  let bond (l : Fin N) := Op.embed (shift l (by omega : 2 ≤ N)) h
  let term (l : Fin N) := ⁅bond l, Op.embed (shift j small) A⁆
  have cut : ∑ l, term l = ∑ a : Fin (n + 2), term (offset p a.val) := by
    let e := shift p room
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)), Finset.sum_image e.injective.injOn]
    · rfl
    intro l _ miss
    have away (i : Fin 2) (a : Fin (n + 1)) :
        shift l (by omega : 2 ≤ N) i ≠ shift j small a := by
      intro eq
      apply miss
      change offset l i.val = offset (offset p 1) a.val at eq
      rw [offset_add, Nat.add_comm 1 a.val] at eq
      fin_cases i
      · simp only [Chain.offset_zero] at eq
        exact Finset.mem_image.mpr ⟨⟨a.val + 1, by omega⟩, Finset.mem_univ _, eq.symm⟩
      · have eq' : l = offset p a.val := (offset_start_injective 1 _ _).mp ((offset_add p a.val 1).symm ▸ eq)
        exact Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, eq'.symm⟩
    exact (commute_embed_of_disjoint _ _ away h A).lie_eq
  have left : term p = Op.embed (shift p room) (growLeft h A) := by
    simp only [term, bond, growLeft, embed_lie, embed_within, Chain.offset_zero, j]
  have right : term (offset p (n + 1)) = -Op.embed (shift j room) (growRight h A) := by
    rw [growRight, embed_lie, embed_within, embed_within, Chain.offset_zero, lie_skew]
    simp only [term, bond, j, offset_add, Nat.add_comm 1 n]
  have inside (a : Fin n) : term (offset p (a.val + 1)) =
      Op.embed (shift j small) ⁅Op.embed (within a.val (by omega : a.val + 2 ≤ n + 1)) h, A⁆ := by
    rw [embed_lie, embed_within]
    simp only [term, bond, j, offset_add, Nat.add_comm 1 a.val]
  change ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, Op.embed (shift j small) A⁆ = _
  rw [Chain.translationSum]
  simp only [Boundary.starts, sum_lie]
  change (∑ l, term l) = _
  rw [cut, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Chain.offset_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc]
  simp_rw [left, right, inside]
  rw [internalBracket, Op.embed_sum]
  abel

private theorem offset_sum {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    (∑ s, f (offset s 1)) = ∑ s, f s :=
  Equiv.sum_comp (Equiv.ofBijective (fun s : Fin N => offset s 1)
    (Finite.injective_iff_bijective.mp fun s t h => (offset_start_injective 1 s t).mp h)) f

/-- All lower and internal corrections are included. A separate density is
allowed at each starting site, including the sites adjacent to the ring seam. -/
theorem hamiltonian_lie_assemble (room : n + 2 ≤ N) (h : Op (Fin d) (Fin 2))
    (A : Density d N (n + 1)) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, assemble (by omega : n + 1 ≤ N) A⁆ =
      assemble room (fun j => growLeft h (A (offset j 1)) - growRight h (A j)) +
        assemble (by omega : n + 1 ≤ N) (fun j => internalBracket h (A j)) := by
  let two : 2 ≤ N := by omega
  let small : n + 1 ≤ N := by omega
  let H := Chain.translationSum .periodic two h
  change ⁅H, ∑ j, Op.embed (shift j small) (A j)⁆ = _
  rw [lie_sum, ← offset_sum (fun j => ⁅H, Op.embed (shift j small) (A j)⁆)]
  dsimp only [H]
  simp_rw [commutator_at room _ h _]
  change (∑ j, (Op.embed (shift j room) (growLeft h (A (offset j 1))) -
    Op.embed (shift (offset j 1) room) (growRight h (A (offset j 1))) +
    Op.embed (shift (offset j 1) small) (internalBracket h (A (offset j 1))))) = _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, assemble, LinearMap.coe_mk,
    AddHom.coe_mk, Op.embed_sub]
  rw [offset_sum (fun j => Op.embed (shift j room) (growRight h (A j))),
    offset_sum (fun j => Op.embed (shift j small) (internalBracket h (A j)))]

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
