module

public import Lean4QIntegrability.Core.Matrix.Symmetry

/-! # Logarithms of products built from mutually commuting blocks -/

namespace Lean4QIntegrability.MatrixPath

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D : Matrix ι ι ℂ}

private theorem product_add (hac : Commute A C) (hbc : Commute B C) (hbd : Commute B D)
    (t : ℝ) :
    splitProduct (A + C) (B + D) t = splitProduct A B t * splitProduct C D t := by
  let z := t / 2
  unfold splitProduct
  rw [smul_add, smul_add, Matrix.exp_add_of_commute _ _ ((hac.smul_left z).smul_right z),
    Matrix.exp_add_of_commute _ _ ((hbd.smul_left z).smul_right z)]
  exact ((hbc.symm.smul_left z).smul_right z).exp.mul_mul_mul_comm _ _

/-- The two generators inside a block need not commute. Only commutators
between the two blocks are required to vanish. -/
public theorem splitPositive_add (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (hac : Commute A C) (had : Commute A D)
    (hbc : Commute B C) (hbd : Commute B D) (t : ℝ) :
    splitPositive (A + C) (B + D) t = splitPositive A B t * splitPositive C D t := by
  have swap : Commute (splitProduct C D t) (splitProduct B A t) :=
    intertwine_splitProduct hc hd hc hd
      (intertwine_splitProduct hb ha hb ha hbc.eq hac.eq t).symm
      (intertwine_splitProduct hb ha hb ha hbd.eq had.eq t).symm t
  unfold splitPositive
  rw [star_splitProduct (ha.add hc) (hb.add hd), star_splitProduct ha hb,
    star_splitProduct hc hd, product_add hac hbc hbd, product_add hbd had hac]
  exact swap.mul_mul_mul_comm _ _

/-- Simultaneous intertwining of both generators intertwines the logarithms. -/
public theorem intertwine_log_splitPositive {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X Y : Matrix κ κ ℂ} {J : Matrix ι κ ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (hax : A * J = J * X) (hby : B * J = J * Y)
    (t : ℝ) :
    CFC.log (splitPositive A B t) * J = J * CFC.log (splitPositive X Y t) :=
  intertwine_log (splitPositive_posDef A B t).isHermitian
    (splitPositive_posDef X Y t).isHermitian (intertwine_splitPositive ha hb hx hy hax hby t)

/-- The two blocks may be evaluated at different times. -/
public theorem commute_log_splitPositive (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (hac : Commute A C) (had : Commute A D)
    (hbc : Commute B C) (hbd : Commute B D) (t u : ℝ) :
    Commute (CFC.log (splitPositive A B t)) (CFC.log (splitPositive C D u)) :=
  intertwine_log_splitPositive ha hb ha hb
    (intertwine_log_splitPositive hc hd hc hd hac.symm.eq had.symm.eq u).symm
    (intertwine_log_splitPositive hc hd hc hd hbc.symm.eq hbd.symm.eq u).symm t

/-- Additivity follows by exponentiating the sum of two commuting Hermitian
logarithms. The logarithms themselves need no branch choices. -/
public theorem log_splitPositive_add (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : C.IsHermitian) (hd : D.IsHermitian) (hac : Commute A C) (had : Commute A D)
    (hbc : Commute B C) (hbd : Commute B D) (t : ℝ) :
    CFC.log (splitPositive (A + C) (B + D) t) =
      CFC.log (splitPositive A B t) + CFC.log (splitPositive C D t) := by
  have e := Matrix.exp_add_of_commute _ _ (commute_log_splitPositive ha hb hc hd hac had hbc hbd t t)
  rw [CFC.exp_log _ (splitPositive_posDef A B t).isStrictlyPositive,
    CFC.exp_log _ (splitPositive_posDef C D t).isStrictlyPositive] at e
  rw [splitPositive_add ha hb hc hd hac had hbc hbd, ← e,
    CFC.log_exp _ (IsSelfAdjoint.log.add IsSelfAdjoint.log)]

variable {α : Type*}

omit [Fintype ι] [DecidableEq ι] in
private theorem hermitian_sum {s : Finset α} {F : α → Matrix ι ι ℂ}
    (h : ∀ i ∈ s, (F i).IsHermitian) : (∑ i ∈ s, F i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

/-- For a finite collection of blocks, commute only generators with distinct
indices. The formula includes the empty collection and all real times. -/
public theorem log_splitPositive_sum (s : Finset α) (A B : α → Matrix ι ι ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) (hB : ∀ i ∈ s, (B i).IsHermitian)
    (hAA : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (A i) (A j))
    (hAB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (A i) (B j))
    (hBB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (B i) (B j)) (t : ℝ) :
    CFC.log (splitPositive (∑ i ∈ s, A i) (∑ i ∈ s, B i) t) =
      ∑ i ∈ s, CFC.log (splitPositive (A i) (B i) t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [splitPositive, splitProduct, NormedSpace.exp_zero, CFC.log_one]
  | @insert i s hi ih =>
    have here := Finset.mem_insert_self i s
    have there : ∀ j ∈ s, j ∈ insert i s := fun _ hj => Finset.mem_insert_of_mem hj
    have ne : ∀ j ∈ s, i ≠ j := fun j hj e => hi (e.symm ▸ hj)
    have ha := fun j hj => hA j (there j hj)
    have hb := fun j hj => hB j (there j hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      log_splitPositive_add (hA i here) (hB i here) (hermitian_sum ha) (hermitian_sum hb)
        (Commute.sum_right s A _ fun j hj => hAA i here j (there j hj) (ne j hj))
        (Commute.sum_right s B _ fun j hj => hAB i here j (there j hj) (ne j hj))
        (Commute.sum_right s A _ fun j hj => (hAB j (there j hj) i here (ne j hj).symm).symm)
        (Commute.sum_right s B _ fun j hj => hBB i here j (there j hj) (ne j hj)),
      ih ha hb (fun j hj k hk => hAA j (there j hj) k (there k hk))
        (fun j hj k hk => hAB j (there j hj) k (there k hk))
        (fun j hj k hk => hBB j (there j hj) k (there k hk))]

end Lean4QIntegrability.MatrixPath
