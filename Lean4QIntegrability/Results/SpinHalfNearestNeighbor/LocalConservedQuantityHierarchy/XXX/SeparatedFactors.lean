module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.RestrictedTransfer

/-! Spectral insertions on two separated sets of bonds give independent factors
of the restricted transfer series. Indices are in open order at a regular cut. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries

private noncomputable def factor {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin n) :
    PowerSeries (Op Spin (Fin (n + 1))) :=
  if i.succ ∈ S then 1 + C (swap i.castSucc i.succ) * X else 1

/-- Two sets of marked vertices have no overlap or consecutive pair across the partition. -/
def OpenSeparated {N : ℕ} (S T : Finset (Fin N)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, s.val + 1 < t.val ∨ t.val + 1 < s.val

private theorem factor_commute {n : ℕ} {S T : Finset (Fin (n + 1))}
    (sep : OpenSeparated S T) (i j : Fin n) : Commute (factor S i) (factor T j) := by
  unfold factor
  split
  · rename_i a
    split
    · rename_i b
      have far := sep i.succ a j.succ b
      simp only [Fin.val_succ] at far
      have neq {x y : Fin (n + 1)} (h : x.val ≠ y.val) : x ≠ y := fun e => h (congrArg Fin.val e)
      have swaps : Commute (swap (B := Spin) i.castSucc i.succ) (swap j.castSucc j.succ) := by
        simpa only [rMatrix, zero_smul, zero_add] using
          rMatrix_commute_of_disjoint (B := Spin) i.castSucc i.succ j.castSucc j.succ
            (neq (by simp; omega)) (neq (by simp; omega)) (neq (by simp; omega)) (neq (by simp; omega)) 0 0
      let F := C (swap (B := Spin) i.castSucc i.succ)
      let G := C (swap (B := Spin) j.castSucc j.succ)
      have fg : Commute F G := swaps.map C
      have fx : Commute (F * X) (G * X) :=
        (fg.mul_right (commute_X F)).mul_left ((commute_X G).symm.mul_right (Commute.refl X))
      exact (Commute.one_left _).add_left ((Commute.one_right _).add_right fx)
    · exact Commute.one_right _
  · exact Commute.one_left _

private theorem product_split {R : Type*} [Monoid R] {n : ℕ} (f g : Fin n → R)
    (comm : ∀ i j, Commute (f i) (g j)) :
    (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih (fun i : Fin n => f i.succ) (fun i : Fin n => g i.succ) (fun i j => comm i.succ j.succ)]
    have pass : Commute (g 0) (List.ofFn fun i : Fin n => f i.succ).prod :=
      Commute.list_prod_right _ _ fun _ mem => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
        exact (comm i.succ 0).symm
    rw [mul_assoc, pass.left_comm, mul_assoc]

/-- At a regular cut separation gives an exact product and the two factors commute. -/
theorem restrictedTransfer_separated {n : ℕ} {S T : Finset (Fin (n + 1))}
    (cutS : 0 ∉ S) (cutT : 0 ∉ T) (sep : OpenSeparated S T) :
    restrictedTransfer (S ∪ T) = restrictedTransfer S * restrictedTransfer T ∧
      Commute (restrictedTransfer S) (restrictedTransfer T) := by
  rw [restrictedTransfer_cut _ (by simpa using And.intro cutS cutT), restrictedTransfer_cut S cutS,
    restrictedTransfer_cut T cutT]
  change (List.ofFn (factor (S ∪ T))).prod = (List.ofFn (factor S)).prod * (List.ofFn (factor T)).prod ∧ _
  have split (i : Fin n) : factor (S ∪ T) i = factor S i * factor T i := by
    by_cases a : i.succ ∈ S <;> by_cases b : i.succ ∈ T <;> simp [factor, a, b]
    have := sep i.succ a i.succ b
    omega
  constructor
  · rw [show factor (S ∪ T) = fun i => factor S i * factor T i from funext split]
    exact product_split _ _ (factor_commute sep)
  · apply Commute.list_prod_left
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    apply Commute.list_prod_right
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact factor_commute sep i j

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
