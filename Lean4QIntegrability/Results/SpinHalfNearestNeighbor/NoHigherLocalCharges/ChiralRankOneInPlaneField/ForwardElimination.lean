module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ForwardRows
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)

private theorem truncate_first {n} (i : Fin n) : Fin.tail (oneZ i.succ) = oneZ i := by
  funext j
  by_cases same : j=i
  · subst j; simp [Fin.tail,oneZ]
  · have ne := fun (e : j.succ=i.succ) => same (Fin.succ_injective _ e)
    simp [Fin.tail,oneZ,allY,Function.update_of_ne same,Function.update_of_ne ne]

private theorem truncate_last {n} (i : Fin n) : Fin.init (oneZ i.castSucc) = oneZ i := by
  funext j
  by_cases same : j=i
  · subst j; simp [Fin.init,oneZ]
  · have ne := fun (e : j.castSucc=i.castSucc) => same (Fin.ext (congrArg (fun q : Fin (n + 1) => q.val) e))
    simp [Fin.init,oneZ,allY,Function.update_of_ne same,Function.update_of_ne ne]

/-- Successive single-defect rows determine the shorter coefficient, starting
at the left boundary. The last row forces the common amplitude to vanish. -/
theorem forward_zero {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos : Fin N) (w : PauliWord (n + 1)) :
    entry Q pos .X w .Z = 0 := by
  classical
  let A := entry Q pos .X (allY (n + 1)) .Z
  let B := ((s*d : ℝ) : ℂ)*A
  have row (j : Fin N) (i : Fin (n + 1)) :
      B + (if i=0 then 0 else lowerPair Q (offset j 1) c d (Fin.tail (oneZ i))) +
        (if i=Fin.last n then (d : ℂ)*alpha Q j n else -lowerPair Q j c d (Fin.init (oneZ i))) = 0 :=
    defect_equation size c d s t g hd Q hc hQ j pos i
  have interior (k : ℕ) (bound : k<n) (j : Fin N) :
      lowerPair Q j c d (oneZ (⟨k,bound⟩ : Fin n)) = ((k:ℂ)+1)*B := by
    induction k generalizing j with
    | zero =>
      let i : Fin n := ⟨0,bound⟩
      have eq := row j i.castSucc
      rw [ite_eq_left (show i.castSucc = 0 from Fin.ext rfl), ite_eq_right (Fin.castSucc_ne_last i), truncate_last] at eq
      change lowerPair Q j c d (oneZ i) = _
      push_cast
      linear_combination -eq
    | succ k ih =>
      let i : Fin n := ⟨k + 1,bound⟩
      let previous : Fin n := ⟨k,by omega⟩
      have other : i.castSucc ≠ 0 := by intro z; have e := congrArg Fin.val z; change k + 1=0 at e; omega
      have eq := row j i.castSucc
      rw [ite_eq_right other, ite_eq_right (Fin.castSucc_ne_last i), truncate_last] at eq
      have prior : Fin.tail (oneZ i.castSucc) = oneZ previous := truncate_first previous
      rw [prior, ih (by omega) (offset j 1)] at eq
      change lowerPair Q j c d (oneZ i) = _
      push_cast
      linear_combination -eq
  have left (i : Fin (n + 1)) (j : Fin N) :
      (if i=0 then 0 else lowerPair Q (offset j 1) c d (Fin.tail (oneZ i))) = (i.val:ℂ)*B := by
    refine Fin.cases ?_ (fun prev => ?_) i
    · simp
    · rw [ite_eq_right (Fin.succ_ne_zero prev), truncate_first, interior prev.val prev.isLt (offset j 1)]
      simp
  have last := row pos (Fin.last n)
  rw [left, ite_eq_left rfl, alpha_at size c d s t g hd Q hc hQ pos pos] at last
  have vanishes : ((n:ℂ)+2)*B = 0 := by
    change B + (n:ℂ)*B + (d:ℂ)*((s:ℂ)*A) = 0 at last
    dsimp [B] at last ⊢
    push_cast at last ⊢
    linear_combination last
  have bzero := (mul_eq_zero.mp vanishes).resolve_left (by exact_mod_cast (show (n:ℝ)+2 ≠ 0 by positivity))
  have azero : A = 0 := (mul_eq_zero.mp bzero).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hd))
  have form := forward_shape size c d s t g hd Q hc hQ pos pos w
  change entry Q pos .X w .Z = if w=allY (n + 1) then A else 0 at form
  simpa only [azero, ite_self] using form

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
