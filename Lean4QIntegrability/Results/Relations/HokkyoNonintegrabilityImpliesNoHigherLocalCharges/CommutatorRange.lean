module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

attribute [local instance] LieRing.ofAssociativeRing

open Chain (offset shift)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint embed_lie)

variable {d m n N k : ℕ}

/-- Embed a subinterval starting p sites into an interval of length n. -/
private def within (p : ℕ) (fits : p + m ≤ n) : Fin m ↪ Fin n where
  toFun i := ⟨p + i.val, by omega⟩
  inj' i j eq := Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

private theorem embed_within (j : Fin N) (hn : n ≤ N) (p : ℕ) (fits : p + m ≤ n)
    (A : Op (Fin d) (Fin m)) :
    Op.embed (shift j hn) (Op.embed (within p fits) A) =
      Op.embed (shift (offset j p) (by omega : m ≤ N)) A := by
  rw [Op.embed_embed]
  congr 1
  ext i
  exact congrArg Fin.val (offset_add j p i.val).symm

/-- Two operators on intervals contained in the same window have their commutator
in the local space of that window's length. -/
private theorem bracket_in_window {r : ℕ} (j : Fin N) (hr : r ≤ N)
    (p q : ℕ) (left : p + m ≤ r) (right : q + n ≤ r)
    (A : Op (Fin d) (Fin m)) (B : Op (Fin d) (Fin n)) :
    ⁅Op.embed (shift (offset j p) (by omega : m ≤ N)) A,
      Op.embed (shift (offset j q) (by omega : n ≤ N)) B⁆ ∈
        Chain.rangeLE (Fin d) .periodic N r := by
  rw [← embed_within j hr p left A, ← embed_within j hr q right B, ← embed_lie]
  exact Chain.embed_shift_mem_rangeLE hr le_rfl (Finset.mem_univ j) _

/-- A bond and a block either commute by disjointness, or fit in the block extended
by one site. The second case includes a bond crossing the cut of the ring. -/
private theorem bond_block {m : ℕ} (two : 2 ≤ N) (room : m + 1 ≤ N) (j l : Fin N)
    (h : Op (Fin d) (Fin 2)) (A : Op (Fin d) (Fin m)) :
    ⁅Op.embed (shift l two) h, Op.embed (shift j (by omega : m ≤ N)) A⁆ ∈
      Chain.rangeLE (Fin d) .periodic N (m + 1) := by
  by_cases left : ∃ i : Fin m, l = offset j i.val
  · obtain ⟨i, rfl⟩ := left
    simpa only [Chain.offset_zero] using
      bracket_in_window j room i.val 0 (by omega) (by omega) h A
  by_cases right : ∃ i : Fin m, offset l 1 = offset j i.val
  · obtain ⟨i, eq⟩ := right
    have start : i.val = 0 := by
      by_contra prev
      apply left
      refine ⟨⟨i.val - 1, by omega⟩, (offset_start_injective 1 _ _).mp ?_⟩
      rw [offset_add, show i.val - 1 + 1 = i.val by omega, eq]
    rw [start, Chain.offset_zero] at eq
    simpa only [Chain.offset_zero, eq] using
      bracket_in_window l room 0 1 (by omega) (by omega) h A
  have disjoint (a : Fin 2) (i : Fin m) : shift l two a ≠ shift j (by omega : m ≤ N) i := by
    fin_cases a
    · simpa only [Chain.shift_apply, Fin.val_zero, Chain.offset_zero] using
        (fun eq => left ⟨i, eq⟩ : l ≠ offset j i.val)
    · exact fun eq => right ⟨i, eq⟩
  rw [(commute_embed_of_disjoint _ _ disjoint h A).lie_eq]
  exact Submodule.zero_mem _

private theorem mem_of_full_ring (positive : 0 < N) (h : N ≤ k) (Q : Op (Fin d) (Fin N)) :
    Q ∈ Chain.rangeLE (Fin d) .periodic N k := by
  let j : Fin N := ⟨0, positive⟩
  have idSite (a : Fin N) : shift j le_rfl a = a := by
    apply Fin.ext
    simp [j, Nat.mod_eq_of_lt a.isLt]
  have placed : Op.embed (shift j le_rfl) Q = Q := by
    ext s t
    rw [Op.embed_apply, ite_eq_left (fun i off => (off i (idSite i)).elim)]
    congr 1 <;> funext a <;> simp only [Function.comp_apply, idSite]
  rw [← placed]
  exact Chain.embed_shift_mem_rangeLE le_rfl h (Finset.mem_univ j) Q

/-- Commutation with the sum of a nearest-neighbor bond density increases the range
of any local operator by at most one. The local operator may depend on the site.
This holds at every ring length admitting a two-site density. -/
public theorem bond_sum_lie_mem (two : 2 ≤ N) (h : Op (Fin d) (Fin 2))
    {Q : Op (Fin d) (Fin N)} (localQ : Q ∈ Chain.rangeLE (Fin d) .periodic N k) :
    ⁅Chain.translationSum .periodic two h, Q⁆ ∈ Chain.rangeLE (Fin d) .periodic N (k + 1) := by
  by_cases room : k + 1 ≤ N
  · induction localQ using Submodule.span_induction with
    | mem Q generator =>
      rcases generator with idQ | ⟨m, hm, short, j, _, A, rfl⟩
      · obtain rfl : Q = 1 := idQ
        simp [Ring.lie_def]
      · simp only [Chain.translationSum, Boundary.starts, sum_lie]
        exact Submodule.sum_mem _ (fun l _ => Chain.rangeLE_mono (by omega : m + 1 ≤ k + 1)
          (bond_block two (by omega) j l h A))
    | zero => simp
    | add A B _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
    | smul a A _ ha => rw [lie_smul]; exact Submodule.smul_mem _ a ha
  · exact mem_of_full_ring (by omega) (by omega) _

/-- Adding an operator of range k cannot affect whether the commutator of a candidate
with the Hamiltonian lies in range k + 1. This discards the lower-order terms in
the finite-ring Hokkyo test. -/
public theorem lie_add_lower_iff {H : ChainFamily .periodic} {h : Op (Fin H.dim) (Fin 2)}
    (density : ReshetikhinCondition.IsBondDensity H h) (allowed : N ∈ H.sizes) (two : 2 ≤ N)
    (Q R : Op (Fin H.dim) (Fin N)) (low : R ∈ Chain.rangeLE (Fin H.dim) .periodic N k) :
    ⁅H.hamiltonian N allowed, Q + R⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N (k + 1) ↔
      ⁅H.hamiltonian N allowed, Q⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N (k + 1) := by
  rw [← density.2 N allowed two, lie_add]
  exact Submodule.add_mem_iff_left _ (bond_sum_lie_mem two h low)

/-- The subinterval starting at a prescribed offset inside a larger window. -/
@[expose] public def Subwindow.within (p : ℕ) (fits : p + m ≤ n) : Fin m ↪ Fin n :=
  (Fin.natAddEmb p).trans (Fin.castLEEmb fits)

/-- A subinterval embedding followed by a periodic placement is a placement
whose start is displaced by the same offset. -/
public theorem Subwindow.embed_within (j : Fin N) (hn : n ≤ N) (p : ℕ) (fits : p + m ≤ n)
    (A : Op (Fin d) (Fin m)) :
    Op.embed (shift j hn) (Op.embed (Subwindow.within p fits) A) =
      Op.embed (shift (offset j p) (by omega : m ≤ N)) A :=
  Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.embed_within j hn p fits A

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
