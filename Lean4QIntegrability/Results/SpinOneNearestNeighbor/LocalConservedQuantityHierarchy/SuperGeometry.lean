module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperClock
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainKernel
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
public import Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.Telescoping
import Mathlib.Tactic.FinCases

/-!
# Inserting one bond or deleting an end site
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint)

theorem front_zero (A : Bond) : front 0 A = A := by
  have r : (within 0 (by decide : 0 + 2 ≤ 2)) = Function.Embedding.refl _ := by
    ext i; fin_cases i <;> rfl
  change Op.embed (within 0 _) A = _
  rw [r]
  ext s t
  rw [Op.embed_apply, ite_eq_left]
  · rfl
  · exact fun i hi => (hi i rfl).elim

theorem glued {A B : Bond} (c : Commute (leftBond A) (rightBond B)) (m : ℕ) :
    Commute (front (m + 1) A) (tail (m + 2) (front m B)) := by
  let e := within 0 (by omega : 0 + 3 ≤ m + 3)
  have g := c.map (emb e)
  have left (X : Bond) : emb e (leftBond X) = front (m + 1) X := by
    change Op.embed e (Op.embed _ X) = Op.embed _ X
    rw [Op.embed_embed]
    congr 1
    ext i
    fin_cases i <;> rfl
  have right (X : Bond) : emb e (rightBond X) = tail (m + 2) (front m X) := by
    change Op.embed e (Op.embed _ X) = Op.embed _ (Op.embed _ X)
    rw [Op.embed_embed, Op.embed_embed]
    congr 1
    ext i
    fin_cases i <;> rfl
  rwa [left, right] at g

def back (m : ℕ) : Bond →+* Endo (m + 2) := emb (within m le_rfl)
def init (m : ℕ) : Endo m →+* Endo (m + 1) := emb (within 0 (by omega))

theorem front_left (A : Bond) : front 1 A = leftBond A := by
  change Op.embed _ A = Op.embed _ A
  congr 1
  ext i; fin_cases i <;> rfl

theorem back_right (A : Bond) : back 1 A = rightBond A := by
  change Op.embed _ A = Op.embed _ A
  congr 1
  ext i; fin_cases i <;> rfl

theorem tail_right (A : Bond) : tail 2 A = rightBond A := back_right A

theorem front_push (A : Bond) (m : ℕ) :
    init (m + 2) (front m A) = front (m + 1) A := by
  change Op.embed _ (Op.embed _ A) = Op.embed _ A
  rw [Op.embed_embed]
  congr 1
  ext i
  change 0 + (0 + i.val) = 0 + i.val
  omega

theorem back_push (A : Bond) (m : ℕ) :
    tail (m + 2) (back m A) = back (m + 1) A := by
  change Op.embed _ (Op.embed _ A) = Op.embed _ A
  rw [Op.embed_embed]
  congr 1
  ext i
  change 1 + (m + i.val) = m + 1 + i.val
  omega

theorem interchange (m : ℕ) (A : Endo m) :
    init (m + 1) (tail m A) = tail (m + 1) (init m A) := by
  change Op.embed _ (Op.embed _ A) = Op.embed _ (Op.embed _ A)
  rw [Op.embed_embed, Op.embed_embed]
  congr 1
  ext i
  change 0 + (1 + i.val) = 1 + (0 + i.val)
  omega

theorem off (A B : Bond) (m : ℕ) :
    Commute (front (m + 2) A) (back (m + 2) B) := by
  change Commute (Op.embed _ A) (Op.embed _ B)
  apply commute_embed_of_disjoint
  intro i j e
  have q := congrArg Fin.val e
  change 0 + i.val = m + 2 + j.val at q
  omega

theorem left_adj (m : ℕ) :
    Commute (front (m + 1) K) (tail (m + 2) (front m K)) :=
  glued adjacent m

theorem right_adj (m : ℕ) :
    Commute (init (m + 2) (back m K)) (back (m + 1) K) := by
  induction m with
  | zero =>
    have e : back 0 K = K := front_zero K
    rw [e, back_right]
    change Commute (front 1 K) _
    rw [front_left]
    exact adjacent
  | succ m ih =>
    rw [← back_push K (m + 1), ← back_push K m, interchange, back_push]
    exact ih.map _

theorem on_left (m : ℕ) :
    front m (V 0) = Op.site field 0 := by
  change Op.embed (within 0 _) (Op.site field 0) = _
  rw [embed_site]; rfl

theorem on_next (m : ℕ) :
    front (m + 1) (V 1) = tail (m + 2) (front m (V 0)) := by
  rw [on_left]
  change Op.embed (within 0 _) (Op.site field 1) = Op.embed _ _
  rw [embed_site, embed_site]
  rfl

theorem skip (m : ℕ) (X : Endo (m + 1)) :
    Commute (front m (V 0)) (tail (m + 1) X) := by
  rw [on_left]
  change Commute _ (Op.embed _ X)
  apply commute_site_embed
  intro j e
  have q := congrArg Fin.val e
  change 1 + j.val = 0 at q
  omega

theorem overlap : leftBond (V 1) = rightBond (V 0) := by
  rw [← front_left, ← tail_right, on_next 0, front_zero]

theorem far : Commute (leftBond K) (rightBond (V 1)) := by
  unfold leftBond rightBond V
  rw [embed_site]
  exact (commute_site_embed _ _ _ (by decide)).symm

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
