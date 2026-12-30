module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainGates
import Mathlib.Tactic.FinCases

/-!
# Opening and closing a row of checked gates

A product on one extra site can be closed by identifying its first
row index with its last column index. Left factors away from that
index pass through the closure.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Subwindow (within)

local notation "sc" => Fin.cons (α := fun _ => Site)
local notation "sn" => Fin.snoc (α := fun _ => Site)

theorem sum_cons {m : ℕ} (f : Config (m + 1) → ℂ) :
    ∑ s, f s = ∑ i : Site, ∑ s : Config m, f (sc i s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Site)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem tail_entry {m : ℕ} (A : Endo m) (a b : Site) (s t : Config m) :
    tail m A (sc a s) (sc b t) = if a = b then A s t else 0 := by
  change Op.embed (within 1 _) A _ _ = _
  rw [Op.embed_apply]
  have e (i : Fin m) : within 1 (by omega : 1 + m ≤ m + 1) i = i.succ :=
    Fin.ext (Nat.add_comm 1 _)
  have ok : (∀ i, (∀ j, within 1 (by omega : 1 + m ≤ m + 1) j ≠ i) →
      sc a s i = sc b t i) ↔ a = b := by
    constructor
    · intro h
      simpa using h 0 (by simp [e])
    · intro h i
      refine Fin.cases (by simp [h]) (fun j hi => ?_) i
      exact (hi j (e j)).elim
  simp only [ok]
  simp [Function.comp_def, e]

theorem front_entry {m : ℕ} (A : Bond) (a b x y : Site) (s t : Config m) :
    front m A (sc a (sc b s)) (sc x (sc y t)) =
      if s = t then A ![a,b] ![x,y] else 0 := by
  let f := within 0 (by omega : 0 + 2 ≤ m + 2)
  change Op.embed f A _ _ = _
  rw [Op.embed_apply]
  have r (i j : Site) (w : Config m) : sc i (sc j w) ∘ f = ![i,j] := by
    funext k
    fin_cases k <;> rfl
  have off : (∀ i, (∀ j, f j ≠ i) → sc a (sc b s) i = sc x (sc y t) i) ↔ s = t := by
    constructor
    · intro e
      funext i
      have out (j : Fin 2) : f j ≠ i.succ.succ := by
        intro eq
        have k := congrArg Fin.val eq
        change 0 + j.val = i.val + 1 + 1 at k
        omega
      simpa using e _ out
    · rintro rfl
      intro i
      refine Fin.cases (fun h => (h 0 rfl).elim) (fun j => ?_) i
      refine Fin.cases (fun h => (h 1 rfl).elim) (fun k _ => ?_) j
      simp
  simp only [off, r]

theorem joined {m : ℕ} (A : Bond) (C : Endo (m + 1)) (a b t : Site)
    (s : Config m) (u : Config (m + 1)) :
    (front m A * tail (m + 1) C) (sc a (sc b s)) (sc t u) =
      ∑ c : Site, A ![a,b] ![t,c] * C (sc c s) u := by
  rw [Matrix.mul_apply, sum_cons]
  simp only [sum_cons (m := m), front_entry, tail_entry, ite_mul, mul_ite, zero_mul,
    mul_zero]
  simp [Finset.sum_ite_irrel]

def close (N : ℕ) : Endo (N + 1) →ₗ[ℂ] Endo N where
  toFun M := Matrix.of fun s t => ∑ a : Site, M (sc a s) (sn t a)
  map_add' A B := by ext s t; simp [Finset.sum_add_distrib]
  map_smul' x A := by ext s t; simp [Finset.mul_sum]

theorem close_mul {N : ℕ} (A : Endo N) (B : Endo (N + 1)) :
    close N (tail N A * B) = A * close N B := by
  ext s t
  change (∑ a : Site, (tail N A * B) (sc a s) (sn t a)) =
    ∑ u : Config N, A s u * (∑ a : Site, B (sc a u) (sn t a))
  simp only [Matrix.mul_apply, sum_cons (m := N), tail_entry, ite_mul, zero_mul,
    Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
