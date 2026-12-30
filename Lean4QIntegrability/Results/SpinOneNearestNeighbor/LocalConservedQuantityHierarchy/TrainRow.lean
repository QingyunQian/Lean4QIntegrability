module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainKernel
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

/-!
# Polynomial entries of a row with a distinguished final vertex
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

abbrev Poly := Polynomial ℂ
abbrev Gate := Matrix (Config 2) (Config 2) Poly
abbrev Aux := Matrix Site Site Poly

def series (P : Gate) : Series 2 := PowerSeries.mk fun k => P.map (fun p => p.coeff k)

def vertex (P : Gate) (s t : Site) : Aux := fun a b => P ![a,s] ![t,b]

def mono (P Q : Gate) (m : ℕ) (s t : Config (m + 1)) : Aux :=
  (List.ofFn fun i : Fin m => vertex P (s i.castSucc) (t i.castSucc)).prod *
    vertex Q (s (Fin.last m)) (t (Fin.last m))

theorem mono_succ (P Q : Gate) (m : ℕ) (s t : Config (m + 2)) :
    mono P Q (m + 1) s t =
      vertex P (s 0) (t 0) * mono P Q m (Fin.tail s) (Fin.tail t) := by
  rw [mono, mono, List.ofFn_succ, List.prod_cons, mul_assoc]
  rfl

theorem mono_all (P : Gate) (m : ℕ) (s t : Config (m + 1)) :
    mono P P m s t = (List.ofFn fun i => vertex P (s i) (t i)).prod := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  rfl

theorem open_entry (P Q : Gate) (m k : ℕ) (a b : Site) (s t : Config (m + 1)) :
    coeff k (row (series P) (series Q) m) (sc a s) (sn t b) =
      (mono P Q m s t a b).coeff k := by
  induction m generalizing a k with
  | zero =>
    have first : sc a s = ![a, s 0] := by funext i; fin_cases i <;> rfl
    have last : sn t b = ![t 0, b] := by funext i; fin_cases i <;> rfl
    rw [first, last, mono]
    simp only [row, series, coeff_mk, Matrix.map_apply, List.ofFn_zero, List.prod_nil, one_mul]
    rfl
  | succ m ih =>
    have l : sc a s = sc a (sc (s 0) (Fin.tail s)) := by rw [Fin.cons_self_tail]
    have r : sn t b = sc (t 0) (sn (Fin.tail t) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [row, coeff_mul, Matrix.sum_apply, l, r, mono_succ, Matrix.mul_apply,
        Polynomial.finsetSum_coeff]
    simp only [coeff_map, joined, ih, vertex, Polynomial.coeff_mul]
    rw [Finset.sum_comm]
    simp only [series, coeff_mk, Matrix.map_apply]

def inserted (P Q : Gate) (m k : ℕ) : Endo (m + 1) :=
  fun s t => ((mono P Q m s t).trace).coeff k

theorem inserted_eq (P Q : Gate) (m k : ℕ) :
    inserted P Q m k = close (m + 1) (coeff k (row (series P) (series Q) m)) := by
  ext s t
  simp only [inserted, Matrix.trace, Matrix.diag_apply, Polynomial.finsetSum_coeff]
  change _ = ∑ a : Site, coeff k (row (series P) (series Q) m) (sc a s) (sn t a)
  simp only [open_entry]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
