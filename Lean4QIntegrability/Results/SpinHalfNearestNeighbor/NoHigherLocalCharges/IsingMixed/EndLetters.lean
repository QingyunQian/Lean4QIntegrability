module

public import Lean4QIntegrability.Knowledge.Pauli.FramedWord
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.PauliHamiltonian

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

private theorem ident (a : Pauli) : a.combine .I = a := by cases a <;> rfl

theorem combine_field_head {n} (p a : Pauli) (v : PauliWord n) :
    PauliWord.combine (Fin.cons a v) (fieldWord 0 p) = Fin.cons (a.combine p) v := by
  funext i
  refine Fin.cases ?_ (fun d => ?_) i <;> simp [PauliWord.combine,fieldWord,ident]

theorem combine_field_last {n} (p a : Pauli) (v : PauliWord n) :
    PauliWord.combine (Fin.snoc v a) (fieldWord (Fin.last n) p) = Fin.snoc v (a.combine p) := by
  funext i
  refine Fin.lastCases ?_ (fun d => ?_) i <;> simp [PauliWord.combine,fieldWord,ident]

theorem combine_bond_head {n} (a b : Pauli) (v : PauliWord n) :
    PauliWord.combine (Fin.cons a (Fin.cons b v)) (bondWord 0) =
      Fin.cons (a.combine .Z) (Fin.cons (b.combine .Z) v) := by
  have next : offset (0 : Fin (n+2)) 1 = (0 : Fin (n+1)).succ := by
    apply Fin.ext
    change (0+1)%(n+2)=0+1
    rw [Nat.mod_eq_of_lt (by omega)]
  funext i
  refine Fin.cases ?_ (fun d => ?_) i
  · simp [PauliWord.combine,bondWord,next]
  · refine Fin.cases ?_ (fun e => ?_) d
    · simp [PauliWord.combine,bondWord,next]
    · have h : e.succ.succ ≠ 1 := fun eq => by
        have := congrArg Fin.val eq
        change e.val+1+1=1%(n+2) at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      simp [PauliWord.combine,bondWord,next,h,ident]

theorem combine_bond_last {n} (a b : Pauli) (v : PauliWord n) :
    PauliWord.combine (Fin.snoc (Fin.snoc v a) b) (bondWord (Fin.last n).castSucc) =
      Fin.snoc (Fin.snoc v (a.combine .Z)) (b.combine .Z) := by
  have next : offset (Fin.last n).castSucc 1 = Fin.last (n+1) := by
    apply Fin.ext
    change (n+1)%(n+2)=n+1
    rw [Nat.mod_eq_of_lt (by omega)]
  funext i
  refine Fin.lastCases ?_ (fun d => ?_) i
  · have ne := Ne.symm (Fin.castSucc_ne_last (Fin.last n))
    simp [PauliWord.combine,bondWord,next,ne]
  · refine Fin.lastCases ?_ (fun e => ?_) d <;> simp [PauliWord.combine,bondWord,next,ident]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
