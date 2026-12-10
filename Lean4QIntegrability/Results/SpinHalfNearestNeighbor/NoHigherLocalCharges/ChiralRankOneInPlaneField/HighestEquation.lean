module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.WindowEquation

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse)

/-- A nonzero response at excessive span must remove one of the tested
endpoints, and it must anticommute at some site different from that endpoint. -/
private theorem highest_support {m k} (c : PauliWord m → ℂ)
    (locality : ∀ u, ¬OpenWithin u k → c u = 0)
    (w v : PauliWord m) (l r : Fin m) (sep : l.val + k ≤ r.val)
    (active : termResponse c w v ≠ 0) :
    (w l = v l ∨ w r = v r) ∧ ∃ i, w i ≠ .I ∧ v i ≠ .I ∧ w i ≠ v i := by
  constructor
  · by_contra! h
    have nonid (i : Fin m) (diff : w i ≠ v i) : (w.combine v) i ≠ .I := by
      simpa [PauliWord.combine] using diff
    have absent := locality (w.combine v) (fun within =>
      (Nat.not_lt.mpr sep) (within l r (nonid l h.1) (nonid r h.2)))
    exact active (by simp [termResponse, absent])
  · by_contra! h
    have phase : w.phase v = v.phase w := by
      apply Finset.prod_congr rfl
      intro i _
      have e := h i
      cases hx : w i <;> cases hy : v i <;> simp_all [Pauli.phase]
    exact active (by simp [termResponse, phase])

private theorem one_support {m} (j i : Fin m) (a : Pauli) (nz : placed j (![a] : PauliWord 1) i ≠ .I) :
    i = j := by
  by_contra ne
  exact nz (placed_miss _ _ _ (fun t => by fin_cases t; simpa using ne))

private theorem two_support {m} (j i : Fin m) (a b : Pauli)
    (nz : placed j (![a, b] : PauliWord 2) i ≠ .I) :
    i = j ∨ i = offset j 1 := by
  by_contra! miss
  apply nz
  apply placed_miss
  intro t
  fin_cases t
  · simpa using miss.1
  · simpa using miss.2

private theorem highest_field_zero {m k} (c : PauliWord m → ℂ)
    (locality : ∀ u, ¬OpenWithin u k → c u = 0)
    (w : PauliWord m) (l r : Fin m) (sep : l.val + k ≤ r.val)
    (hl : w l ≠ .I) (hr : w r ≠ .I) (j : Fin m) (a : Pauli) :
    termResponse c w (placed j (![a] : PauliWord 1)) = 0 := by
  by_contra active
  have ⟨endpoint, i, _, vi, diff⟩ := highest_support c locality w _ l r sep active
  have hi := one_support _ _ _ vi
  rcases endpoint with el | er
  · have eq : i = l := hi.trans (one_support _ _ _ (el ▸ hl)).symm
    exact diff (eq ▸ el)
  · have eq : i = r := hi.trans (one_support _ _ _ (er ▸ hr)).symm
    exact diff (eq ▸ er)

private theorem highest_bond_positions {m k} (c : PauliWord m → ℂ)
    (locality : ∀ u, ¬OpenWithin u k → c u = 0)
    (w : PauliWord m) (l r : Fin m) (sep : l.val + k ≤ r.val)
    (hl : w l ≠ .I) (hr : w r ≠ .I) (inside : ∀ t, w t ≠ .I → l.val ≤ t.val ∧ t.val ≤ r.val)
    (padL : 0 < l.val) (padR : r.val + 1 < m) (j : Fin m) (a b : Pauli)
    (active : termResponse c w (placed j (![a, b] : PauliWord 2)) ≠ 0) :
    j = l ∨ j.val + 1 = r.val := by
  obtain ⟨endpoint, i, wi, vi, diff⟩ := highest_support c locality w _ l r sep active
  have bounds := inside i wi
  have next : (offset j 1).val = (j.val+1)%m := rfl
  have jl := j.isLt
  have wrap (e : ¬ j.val+1 < m) : (offset j 1).val = 0 := by
    have last : j.val+1=m := by omega
    simp [last]
  rcases endpoint with el | er
  · have il : i ≠ l := fun e => diff (e ▸ el)
    rcases two_support j l a b (el ▸ hl) with eq | eq
    · exact Or.inl eq.symm
    · have ij : i = j := (two_support _ _ _ _ vi).resolve_right (fun en => il (en.trans eq.symm))
      subst i
      have left := congrArg Fin.val eq
      by_cases good : j.val+1 < m
      · rw [next, Nat.mod_eq_of_lt good] at left; omega
      · rw [wrap good] at left; omega
  · have ir : i ≠ r := fun e => diff (e ▸ er)
    rcases two_support j r a b (er ▸ hr) with eq | eq
    · have ij : i = offset j 1 := (two_support _ _ _ _ vi).resolve_left (fun en => ir (en.trans eq.symm))
      have right := congrArg Fin.val eq
      have activeVal := congrArg Fin.val ij
      rw [next, Nat.mod_eq_of_lt (by omega)] at activeVal
      omega
    · have right := congrArg Fin.val eq
      by_cases good : j.val + 1 < m
      · exact Or.inr (by simpa [next, Nat.mod_eq_of_lt good] using right.symm)
      · rw [wrap good] at right; omega

/-- For a probe one site longer than the charge, only the two inner boundary
bonds survive. This applies to every directed exchange, without momentum or
translation assumptions on the charge. The right bond starts at `pred`. -/
theorem highest_equation {N m k} (gap : m + k ≤ N) (hk : 2 ≤ k)
    (p : Parameters) (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic p N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N k) (start : Fin N) (w : PauliWord m)
    (l pred r : Fin m) (span : l.val + k = r.val) (neighbor : pred.val + 1 = r.val)
    (hl : w l ≠ .I) (hr : w r ≠ .I) (inside : ∀ t, w t ≠ .I → l.val ≤ t.val ∧ t.val ≤ r.val)
    (padL : 0 < l.val) (padR : r.val + 1 < m) :
    let c := fun u => (placed start u).coeff Q
    ∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
      (termResponse c w (placed l (![axis a, axis b] : PauliWord 2)) +
       termResponse c w (placed pred (![axis a, axis b] : PauliWord 2))) = 0 := by
  classical
  let c := fun u : PauliWord m => (placed start u).coeff Q
  have localCoeffs : ∀ u, ¬OpenWithin u k → c u = 0 := fun u =>
    coeff_placed_zero hQ start u gap
  have ends (i : Fin m) (endpt : i.val = 0 ∨ i.val + 1 = m) : w i = .I := by
    by_contra active
    have := inside i active
    omega
  have row := window_equation (by omega : m < N) (by omega) p Q hc start w ends
  have zeroFields (a : Fin 3) (d : Fin m) :
      termResponse c w (placed d (![axis a] : PauliWord 1)) = 0 :=
    highest_field_zero c localCoeffs w l r span.le hl hr d (axis a)
  have bond (a b : Pauli) :
      (∑ d : Fin m, termResponse c w (placed d (![a, b] : PauliWord 2))) =
      termResponse c w (placed l (![a, b] : PauliWord 2)) +
      termResponse c w (placed pred (![a, b] : PauliWord 2)) := by
    have ne : l ≠ pred := by intro e; have := congrArg Fin.val e; omega
    rw [← Finset.sum_subset (Finset.subset_univ {l,pred})]
    · simp [ne]
    · intro d _ outside
      by_contra active
      rcases highest_bond_positions c localCoeffs w l r span.le hl hr inside padL padR d a b active with eq | eq
      · exact outside (by simp [eq])
      · have same : d = pred := Fin.ext (by omega)
        exact outside (by simp [same])
  change (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
    ∑ d : Fin m, termResponse c w (placed d (![axis a, axis b] : PauliWord 2))) +
    (∑ a : Fin 3, (p.b a : ℂ) *
      ∑ i : Fin m, termResponse c w (placed i (![axis a] : PauliWord 1))) = 0 at row
  simpa only [zeroFields, Finset.sum_const_zero, mul_zero, add_zero, bond] using row

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
