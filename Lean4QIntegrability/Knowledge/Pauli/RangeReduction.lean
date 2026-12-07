module

public import Lean4QIntegrability.Knowledge.Pauli.Window

@[expose] public section

namespace Lean4QIntegrability

open Chain (offset)

/-- A supported word is determined by its factors in the supporting cyclic interval. -/
theorem eq_placed_of_support {N m} {w : PauliWord N} (s : Fin N) (hm : m ≤ N)
    (hs : ∀ i, w i ≠ .I → ∃ d < m, i = offset s d) :
    w = placed s (fun a : Fin m => w (offset s a.val)) := by
  funext i
  by_cases hit : ∃ d : Fin m, i = offset s d.val
  · obtain ⟨d,rfl⟩ := hit
    exact (placed_at s (fun a : Fin m => w (offset s a.val)) hm d).symm
  · rw [placed_miss _ _ _ (fun d hd => hit ⟨d,hd⟩)]
    by_contra hn
    obtain ⟨d,hd,e⟩ := hs i hn
    exact hit ⟨⟨d,hd⟩,e⟩

/-- Reducing the range amounts to eliminating the Pauli coefficients with
a nonidentity factor at both ends of a maximal interval. -/
theorem reduce_of_top_zero {N k} (hN : k + 1 ≤ N) {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (k + 1))
    (top : ∀ (s : Fin N) (v : PauliWord (k + 1)), v 0 ≠ .I → v (Fin.last k) ≠ .I →
      (placed s v).coeff Q = 0) : Q ∈ Chain.rangeLE (Fin 2) .periodic N k := by
  classical
  rw [← PauliWord.reconstruct hQ]
  apply Submodule.sum_mem
  intro w _
  by_cases short : w.Within k
  · exact Submodule.smul_mem _ _ (PauliWord.mem_rangeLE short)
  have hc : w.coeff Q = 0 := by
    by_cases hw : w.Within (k+1)
    · rcases hw with hi | ⟨s,hs⟩
      · exact (short (Or.inl hi)).elim
      let v (a : Fin (k+1)) := w (offset s a.val)
      have e : w = placed s v := eq_placed_of_support s hN hs
      have l : v 0 ≠ .I := by
        intro hl
        apply short
        refine Or.inr ⟨offset s 1, fun i hn => ?_⟩
        obtain ⟨d,hd,rfl⟩ := hs i hn
        cases d with
        | zero => exact (hn hl).elim
        | succ d => exact ⟨d, by omega, by rw [offset_add, Nat.add_comm]⟩
      have r : v (Fin.last k) ≠ .I := by
        intro hr
        apply short
        refine Or.inr ⟨s, fun i hn => ?_⟩
        obtain ⟨d,hd,rfl⟩ := hs i hn
        by_cases he : d=k
        · subst d; exact (hn hr).elim
        · exact ⟨d,by omega,rfl⟩
      exact (congrArg (fun u : PauliWord N => u.coeff Q) e).trans (top _ _ l r)
    · exact PauliWord.coeff_eq_zero_of_not_within hQ _ hw
  simp [hc]

/-- Lift an endpoint classification on exactly k sites to a larger open window.
If the window has additional support outside the endpoints, locality handles it. -/
theorem lift_endpoint_zero {b : Boundary} {N m k} (hk : 0 < k) (hm : m + k ≤ N)
    {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) b N k) (P : Pauli → Pauli → Prop)
    (level : ∀ (s : Fin N) (v : PauliWord k), P (v ⟨0, hk⟩) (v ⟨k - 1, by omega⟩) →
      (placed s v).coeff Q = 0)
    (j : Fin N) (l r : Fin m) (span : l.val + k = r.val + 1) (w : PauliWord m)
    (hl : w l ≠ .I) (hr : w r ≠ .I) (ok : P (w l) (w r)) : (placed j w).coeff Q = 0 := by
  by_cases hw : OpenWithin w k
  · have fit : l.val+k ≤ m := by have := r.isLt; omega
    let v (i : Fin k) := w ⟨l.val+i.val, by have := i.isLt; omega⟩
    have e : w = placed l v := by
      funext i
      rw [placed_on_interval l v fit]
      split
      · rename_i h
        congr 1
        apply Fin.ext
        dsimp [v]
        omega
      · rename_i h
        by_contra hn
        have h₁ := hw i r hn hr
        have h₂ := hw l i hl hn
        omega
    have vl : v ⟨0,by omega⟩ = w l := by simp [v]
    have vr : v ⟨k-1,by omega⟩ = w r := by
      apply congrArg w
      apply Fin.ext
      change l.val + (k-1) = r.val
      omega
    rw [e, placed_nested j l v fit (by omega)]
    exact level _ v (by rwa [vl,vr])
  · exact coeff_placed_zero hQ j w hm hw

end Lean4QIntegrability
