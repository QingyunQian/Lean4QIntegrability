module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.KernelRank
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.NestedBonds
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! Nested commutators of adjacent bonds on a finite open window. Natural
embeddings into a larger window preserve both the string and its internal
insertions. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Subwindow (within embed_within)
open Results.XXZ.NoHigherLocalCharges.ZeroField (embed_lie commute_embed_of_disjoint)
open NestedBonds
attribute [local instance] LieRing.ofAssociativeRing
namespace PhysicalStrings

variable {d k m : ℕ} (h : Op (Fin d) (Fin 2))

noncomputable def bond (k : ℕ) (p : ℕ) : Op (Fin d) (Fin k) :=
  if fits : p + 2 ≤ k then Op.embed (within p fits) h else 0

private theorem separated (k i n : ℕ) : Separated (bond h k) i n := by
  intro a b _ distance _
  by_cases ha : a + 2 ≤ k
  · by_cases hb : b + 2 ≤ k
    · simp only [bond, dite_eq_left ha, dite_eq_left hb]
      refine (commute_embed_of_disjoint _ _ ?_ _ _).lie_eq
      intro x y he
      have e := congrArg Fin.val he
      change a + x.val = b + y.val at e
      omega
    · simp [bond, hb]
  · simp [bond, ha]

private theorem embed_bond (p : ℕ) (fit : p + m ≤ k) (a : ℕ) (inside : a + 2 ≤ m) :
    Op.embed (within p fit) (bond h m a) = bond h k (p + a) := by
  have large : p + a + 2 ≤ k := by omega
  rw [bond, dite_eq_left inside, bond, dite_eq_left large, Op.embed_embed]
  congr 1
  ext j
  change p + (a + j.val) = p + a + j.val
  omega

private theorem embed_chain (p : ℕ) (fit : p + m ≤ k) (i n : ℕ) (inside : i + n + 2 ≤ m) :
    Op.embed (within p fit) (chain (bond h m) i n) = chain (bond h k) (p + i) n := by
  induction n with
  | zero => exact embed_bond h p fit i inside
  | succ n ih =>
    rw [chain, embed_lie, ih (by omega), embed_bond h p fit (i + n + 1) (by omega), chain]
    congr 2
    omega

noncomputable def string (n : ℕ) : Op (Fin d) (Fin (n + 2)) := chain (bond h (n + 2)) 0 n

noncomputable def inside (n s : ℕ) : Op (Fin d) (Fin (n + 2)) := insertion (bond h (n + 2)) 0 n s

private theorem embed_string (p n : ℕ) (fit : p + (n + 2) ≤ k) :
    Op.embed (within p fit) (string h n) = chain (bond h k) p n := by
  simpa only [string, Nat.add_zero] using embed_chain h p fit 0 n (by omega)

private theorem embed_inside (p n s : ℕ) (fit : p + (n + 2) ≤ k) (hs : s ≤ n) :
    Op.embed (within p fit) (inside h n s) = insertion (bond h k) p n s := by
  rw [inside, insertion, embed_lie, embed_bond h p fit (0 + s) (by omega),
    embed_chain h p fit 0 n (by omega), insertion, Nat.add_zero, Nat.zero_add]

@[simp] theorem string_zero : string h 0 = h := by
  rw [string, chain, bond, dite_eq_left (by decide : 0 + 2 ≤ 2)]
  exact Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.embed_eq_self _
    (fun j => Fin.ext (by change 0 + j.val = j.val; omega)) h

theorem string_right (n : ℕ) : growRight h (string h n) = string h (n + 1) := by
  rw [growRight, embed_string, string, chain]
  congr 1
  simp [bond]

theorem string_left (n : ℕ) : growLeft h (string h n) = string h (n + 1) := by
  rw [growLeft, embed_string, string, chain_left 0 n (separated h _ _ _)]
  rfl

theorem inside_right (n s : ℕ) (before : s < n) :
    inside h (n + 1) s = growRight h (inside h n s) := by
  rw [growRight, embed_inside h 0 n s _ (by omega), inside, insertion_right 0 n s before (separated h _ _ _)]
  congr 1
  simp [bond]

theorem inside_left (n s : ℕ) (after : 1 ≤ s) (within : s ≤ n) :
    inside h (n + 1) (s + 1) = growLeft h (inside h n s) := by
  rw [growLeft, embed_inside h 1 n s _ within, inside, insertion_left 0 n s after within (separated h _ _ _)]
  rfl

theorem inside_middle : inside h 2 1 + inside h 2 1 =
    growRight h (inside h 1 1) + growLeft h (inside h 1 0) := by
  rw [growRight, growLeft, embed_inside h 0 1 1 _ le_rfl, embed_inside h 1 1 0 _ (by omega)]
  exact insertion_middle 0 (separated h 4 0 2)

theorem internal_string (n : ℕ) :
    internalBracket h (string h n) = ∑ s : Fin (n + 1), inside h n s.val := by
  apply Finset.sum_congr rfl
  intro s _
  change _ = ⁅bond h (n + 2) (0 + s.val),string h n⁆
  rw [Nat.zero_add, bond, dite_eq_left (by omega)]

variable {N : ℕ} {u : Op (Fin d) (Fin 2)} (hd : 0 < d) (strict : HokkyoNonintegrability.IsStrictPart h u)
  (inj : HokkyoNonintegrability.InjectiveInteraction u)

noncomputable def charge (n : ℕ) (fits : n + 2 ≤ N) : Op (Fin d) (Fin N) :=
  assemble fits (fun _ => string h n)

theorem charge_lie (n : ℕ) (room : n + 3 ≤ N) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h, charge h n (by omega : n + 2 ≤ N)⁆ =
      assemble (by omega : n + 2 ≤ N) (fun _ => internalBracket h (string h n)) := by
  rw [charge, hamiltonian_lie_assemble room]
  simp only [string_left, string_right, sub_self]
  change assemble room 0 + _ = _
  rw [map_zero, zero_add]

noncomputable def top (n : ℕ) : Highest d N n := Highest.read hd (fun _ => string h n)

theorem top_iterated (n : ℕ) :
    top (N := N) h hd n = (Highest.physicalExtensions N hd strict inj).iterated (top h hd 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Extensions.iterated, ← ih]
    change Highest.read hd (fun _ => string h (n + 1)) = _
    simp_rw [← string_left h n]
    exact Highest.read_left hd h (fun _ => string h n)

noncomputable def insertions : (Highest.physicalExtensions N hd strict inj).Insertions where
  value n s := Highest.read hd (fun _ => inside h (n + 1) s)
  right n s before := by
    rw [inside_right h (n + 1) s before]
    exact Highest.read_right hd h _
  left n s after stop := by
    rw [inside_left h (n + 1) s after stop]
    exact Highest.read_left hd h (fun _ => inside h (n + 1) s)
  middle := by
    rw [← map_add]
    change Highest.read hd (fun _ : Fin N => inside h 2 1 + inside h 2 1) = _
    simp_rw [inside_middle]
    change Highest.read hd ((fun _ : Fin N => growRight h (inside h 1 1)) +
      (fun _ : Fin N => growLeft h (inside h 1 0))) = _
    rw [map_add, Highest.read_right hd h (fun _ : Fin N => inside h 1 1),
      Highest.read_left hd h (fun _ : Fin N => inside h 1 0)]
    rfl

theorem internal_class (n : ℕ) :
    ((Highest.physicalExtensions N hd strict inj).corrections n).mkQ
      (Highest.read hd (fun _ => internalBracket h (string h (n + 1)))) =
        ∑ s : Fin (n + 2), (insertions h hd strict inj).atOrder n s.val := by
  simp_rw [internal_string]
  have sum : (fun _ : Fin N => ∑ s : Fin (n + 2), inside h (n + 1) s.val) =
      ∑ s : Fin (n + 2), (fun _ : Fin N => inside h (n + 1) s.val) := by ext; simp [Finset.sum_apply]
  rw [sum, map_sum, map_sum]
  rfl

end PhysicalStrings
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
