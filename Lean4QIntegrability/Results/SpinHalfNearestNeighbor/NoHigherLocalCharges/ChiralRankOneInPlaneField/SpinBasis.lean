module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.InteriorMatrix
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.OpenSegment
import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open RankOneOpen

/-- Boolean true denotes the +1 eigenvector of the native Pauli Z matrix. -/
def spinIndex : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun i := decide (i = 0)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def configIndex (m : ℕ) : Configuration m ≃ (Fin m → Fin 2) :=
  Equiv.piCongrRight fun _ => spinIndex

noncomputable def spinBasis (m : ℕ) : Op (Fin 2) (Fin m) ≃ₐ[ℂ] Matrix (Configuration m) (Configuration m) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (configIndex m).symm

theorem spinBasis_apply {m} (M : Op (Fin 2) (Fin m)) (x y : Configuration m) :
    spinBasis m M x y = M (fun i => spinIndex (x i)) (fun i => spinIndex (y i)) := rfl

private theorem field_def {m} (i : Fin m) (a : Pauli) (j : Fin m) :
    placed i (![a] : PauliWord 1) j = if j=i then a else .I := by
  by_cases eq : j=i
  · subst j
    simpa using placed_at i (![a] : PauliWord 1) (show 1 ≤ m from i.pos) 0
  · simp [eq, placed_miss i (![a] : PauliWord 1) j (fun t => by fin_cases t; simpa using eq)]

private theorem site_entry {m} (i : Fin m) (a : Pauli) (x y : Configuration m) :
    spinBasis m (placed i (![a] : PauliWord 1)).matrix x y =
    if ∀ t, t ≠ i → x t = y t then a.matrix (spinIndex (x i)) (spinIndex (y i)) else 0 := by
  classical
  rw [spinBasis_apply]
  change (∏ t, (placed i (![a] : PauliWord 1) t).matrix (spinIndex (x t)) (spinIndex (y t))) = _
  split
  next agrees =>
    rw [Finset.prod_eq_single i]
    · simp [field_def]
    · intro t _ other
      rw [field_def, ite_eq_right other, agrees t other]
      exact Matrix.one_apply_eq _
    · simp
  next differs =>
    push Not at differs
    obtain ⟨j,ne,changeAt⟩ := differs
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [field_def,ne,Pauli.matrix,changeAt]

private theorem flip_differs {m} (y : Configuration m) (i : Fin m) : flip y i ≠ y := by
  intro eq; have same := congrFun eq i; simp [RankOneOpen.flip] at same

private theorem site_expand {m} (i : Fin m) (a : Pauli) (x y : Configuration m) :
    spinBasis m (placed i (![a] : PauliWord 1)).matrix x y =
      (if x=y then a.matrix (spinIndex (y i)) (spinIndex (y i)) else 0) +
      (if x=flip y i then a.matrix (spinIndex (!y i)) (spinIndex (y i)) else 0) := by
  rw [site_entry]
  by_cases off : ∀ t, t ≠ i → x t = y t
  · rw [ite_eq_left off]
    by_cases atI : x i = y i
    · have eq : x = y := by
        funext t
        by_cases ti : t = i
        · exact ti ▸ atI
        · exact off t ti
      subst x; simp [Ne.symm (flip_differs y i)]
    · have inv : x i = !y i := by cases hx : x i <;> cases hy : y i <;> simp_all
      have eq : x = flip y i := by
        funext t
        by_cases ti : t=i
        · subst t; simp [RankOneOpen.flip,inv]
        · simpa [RankOneOpen.flip,Function.update_of_ne ti] using off t ti
      have distinct : x ≠ y := fun e => atI (congrFun e i)
      rw [ite_eq_right distinct, ite_eq_left eq, zero_add, inv]
  · have ne : x ≠ y := fun e => off (fun t _ => congrFun e t)
    have nf : x ≠ flip y i := fun e => off (fun t ti => by simp [e,RankOneOpen.flip,Function.update_of_ne ti])
    simp [off,ne,nf]

theorem x_site {m} (i : Fin m) (x y : Configuration m) :
    spinBasis m (placed i (![.X] : PauliWord 1)).matrix x y = if x=flip y i then 1 else 0 := by
  rw [site_expand]
  cases h : y i <;> simp [spinIndex,Pauli.matrix]

theorem y_site {m} (i : Fin m) (x y : Configuration m) :
    spinBasis m (placed i (![.Y] : PauliWord 1)).matrix x y =
      if x=flip y i then (spinSign (y i) : ℂ)*Complex.I else 0 := by
  rw [site_expand]
  cases h : y i <;> simp [spinIndex,Pauli.matrix,spinSign]

theorem z_site {m} (i : Fin m) : spinBasis m (placed i (![.Z] : PauliWord 1)).matrix = RankOneOpen.axis i := by
  ext x y
  rw [site_expand]
  by_cases eq : x=y
  · subst x; cases h : y i <;> simp [spinIndex, Pauli.matrix, RankOneOpen.axis, spinSign,h]
  · cases h : y i <;> simp [spinIndex, Pauli.matrix, RankOneOpen.axis, eq]

theorem first_axis (n : ℕ) : spinBasis (n + 1) (firstZ n).matrix = RankOneOpen.axis (0 : Fin (n + 1)) := by
  have eq : firstZ n = placed (0 : Fin (n + 1)) (![.Z] : PauliWord 1) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [firstZ,field_def]
  rw [eq,z_site]

theorem bond_factor {n} (i : Fin n) (a b : Pauli) :
    (placed i.castSucc (![a, b] : PauliWord 2)).matrix =
      (placed i.castSucc (![a] : PauliWord 1)).matrix * (placed i.succ (![b] : PauliWord 1)).matrix := by
  let u := placed i.castSucc (![a] : PauliWord 1)
  let v := placed i.succ (![b] : PauliWord 1)
  let w := placed i.castSucc (![a, b] : PauliWord 2)
  have different : i.castSucc ≠ i.succ := by
    intro e; have h := congrArg Fin.val e; change i.val=i.val + 1 at h; omega
  have next : Chain.offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
  have fase : u.phase v = 1 := by
    apply Finset.prod_eq_one
    intro j _
    by_cases atI : j=i.castSucc
    · subst j; cases a <;> simp [u,v,field_def,different,Pauli.phase]
    · by_cases atJ : j=i.succ
      · subst j; cases b <;> simp [u,v,field_def,atI,Pauli.phase]
      · simp [u,v,field_def,atI,atJ,Pauli.phase]
  have hits : u.combine v = w := by
    funext j
    by_cases atI : j=i.castSucc
    · subst j
      have term := placed_at i.castSucc (![a, b] : PauliWord 2) (by have := i.isLt; omega) 0
      cases a <;> simpa [u,v,w,PauliWord.combine,field_def,different,Pauli.combine] using term.symm
    · by_cases atJ : j=i.succ
      · subst j
        have term := placed_at i.castSucc (![a, b] : PauliWord 2) (by have := i.isLt; omega) 1
        simpa [u,v,w,PauliWord.combine,field_def,atI,next,Pauli.combine] using term.symm
      · have out : w j = .I := by
          apply placed_miss
          intro t; fin_cases t
          · simpa using atI
          · simpa [next] using atJ
        simp [u,v,PauliWord.combine,field_def,atI,atJ,out,Pauli.combine]
  change w.matrix = u.matrix * v.matrix
  rw [PauliWord.matrix_mul,fase,hits,one_smul]

theorem bond_z_entry {n} (i : Fin n) (a : Pauli) (x y : Configuration (n + 1)) :
    spinBasis (n + 1) (placed i.castSucc (![a, .Z] : PauliWord 2)).matrix x y =
      spinBasis (n + 1) (placed i.castSucc (![a] : PauliWord 1)).matrix x y * (spinSign (y i.succ) : ℂ) := by
  rw [bond_factor, map_mul, z_site]
  simp [RankOneOpen.axis,Matrix.mul_diagonal]

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
