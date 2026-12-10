module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.PhysicalRows

/-! Exact localization of the complete ring equation on a maximal test window. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Chain (offset)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis hamiltonian)

private theorem far_pair {N k} (hN : 2 * k ≤ N) (s : Fin N) (w : PauliWord N)
    (left : w s ≠ .I) (right : w (offset s k) ≠ .I) : ¬ w.Within k := by
  rintro (empty | ⟨j, inside⟩)
  · exact left (empty s)
  obtain ⟨a, ha, ea⟩ := inside s left
  obtain ⟨b, hb, eb⟩ := inside (offset s k) right
  rw [ea, offset_add] at eb
  have eq := (offset_injective j (by omega : a + k < N) (by omega : b < N)).mp eb
  omega

private theorem combine_I (a : Pauli) : a.combine .I = a := by cases a <;> rfl
private theorem I_combine (a : Pauli) : Pauli.I.combine a = a := by cases a <;> rfl

/-- All starts outside the open bonds of the test window give zero. In the two
cases of one-site overlap, the pulled-back word has two sites separated by a
full allowed range. This covers the bond crossing the closing edge as well. -/
theorem exterior_bond_zero {N n} (hN : 2 * (n + 2) ≤ N) (s : Fin N) (v : PauliWord (n + 2))
    (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 1)) ≠ .I) (d : Fin N) (hd : n + 1 ≤ d.val)
    (a b : Pauli) (ha : a ≠ .I) (hb : b ≠ .I) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2)) :
    (placed s v).response (placed (offset s d.val) ![a,b]) Q = 0 := by
  let w := placed s v
  let j := offset s d.val
  let last := offset s (n + 1)
  have room : n + 2 ≤ N := by omega
  have val₀ : w s = v 0 := by simpa [w] using placed_at s v room 0
  have val₁ : w last = v (Fin.last (n + 1)) := placed_at s v room (Fin.last (n + 1))
  have outside (e : ℕ) (lo : n + 2 ≤ e) (hi : e < N) : w (offset s e) = .I := by
    apply placed_outside
    simpa [relative_offset, Nat.mod_eq_of_lt hi] using lo
  change w.response (placed j ![a,b]) Q = 0
  rw [bond_response (by omega)]
  by_cases er : d.val = n + 1
  · have eq : j = last := congrArg (offset s) er
    have step : offset j 1 = offset s (n + 2) := by rw [eq]; exact offset_add s (n + 1) 1
    have ne (e : ℕ) (he : e < N) (hn : e ≠ 0) : offset s e ≠ s := by
      simpa using (offset_injective s he (by omega : 0 < N)).not.mpr hn
    have js : s ≠ j := by rw [eq]; exact (ne _ (by omega) (by omega)).symm
    have ss : s ≠ offset j 1 := by rw [step]; exact (ne _ (by omega) (by omega)).symm
    have jd : offset s (n + 2) ≠ j := by
      rw [eq]; exact (offset_injective s (by omega) (by omega)).not.mpr (by omega)
    have z := PauliWord.coeff_eq_zero_of_not_within rangeQ _ (far_pair hN s
      (w.combine (placed j ![a,b])) (by simpa [PauliWord.combine, bond_letters (by omega : 2 ≤ N),
          js, ss, combine_I, val₀] using hl) (by
        simpa [PauliWord.combine, bond_letters (by omega : 2 ≤ N), jd, step,
          outside (n + 2) (le_refl _) (by omega), I_combine] using hb))
    rw [z, mul_zero]
  have first := outside d.val (by omega) d.isLt
  have wf : w j = .I := first
  by_cases el : d.val + 1 = N
  · have end_ : offset s N = s := by
      apply Fin.ext
      simp [offset, Nat.mod_eq_of_lt s.isLt]
    have step : offset j 1 = s := by rw [show j = offset s d.val from rfl, offset_add, el, end_]
    have eq : offset j (n + 2) = last := by
      rw [show n + 2 = 1 + (n + 1) by omega]
      rw [← offset_add, step]
    have jn : j ≠ last :=
      (offset_injective s d.isLt (by omega)).not.mpr (by omega)
    have ns : last ≠ s := by
      simpa [last] using (offset_injective s (by omega : n + 1 < N)
        (by omega : 0 < N)).not.mpr (by omega)
    have z := PauliWord.coeff_eq_zero_of_not_within rangeQ _ (far_pair hN j
      (w.combine (placed j ![a,b])) (by
        simpa [PauliWord.combine, bond_letters (by omega : 2 ≤ N), wf, I_combine] using ha)
      (by simpa [eq, PauliWord.combine, bond_letters (by omega : 2 ≤ N), jn.symm, step,
        ns, combine_I, val₁] using hr))
    rw [z, mul_zero]
  · have wd : w (offset j 1) = .I := by
      rw [show j = offset s d.val from rfl, offset_add]
      exact outside _ (by omega) (by have := d.isLt; omega)
    rw [wf, wd]
    cases a <;> cases b <;> simp [bondFactor, Pauli.phase]

private theorem sum_window {N m} (hm : m ≤ N) (s : Fin N) (f : Fin N → ℂ)
    (outside : ∀ d : Fin N, m ≤ d.val → f (offset s d.val) = 0) :
    ∑ j : Fin N, f j = ∑ d : Fin m, f (offset s d.val) := by
  classical
  let embed (d : Fin m) := offset s d.val
  have inj : Function.Injective embed := fun a b eq =>
    Fin.ext ((offset_injective s (a.isLt.trans_le hm) (b.isLt.trans_le hm)).mp eq)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed)), Finset.sum_image inj.injOn]
  intro j _ miss
  let d := j - s
  have e : offset s d.val = j := offset_relative s j
  rw [← e]
  apply outside
  by_contra! h
  exact miss (Finset.mem_image.mpr ⟨⟨d.val, h⟩, Finset.mem_univ _, e⟩)

/-- The maximal-window formula with its actual commutator coefficient. -/
theorem maximal_window_coefficient {N n} (hN : 2 * (n + 2) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2))
    (s : Fin N) (v : PauliWord (n + 2)) (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 1)) ≠ .I) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ =
    (∑ a, ∑ b, (p.J a b : ℂ) * ∑ d : Fin (n + 1),
      (placed s v).response (placed (offset s d.val) ![axis a, axis b]) Q) +
    (∑ a, (p.b a : ℂ) * ∑ d : Fin (n + 2),
      (placed s v).response (placed (offset s d.val) ![axis a]) Q) := by
  have bond (a b : Fin 3) := sum_window (by omega : n + 1 ≤ N) s
    (fun j => (placed s v).response (placed j ![axis a, axis b]) Q)
    (fun d hd => exterior_bond_zero hN s v hl hr d hd _ _ (XYZZeroField.axis_ne_I a)
      (XYZZeroField.axis_ne_I b) hQ)
  have field (a : Fin 3) := sum_window (by omega : n + 2 ≤ N) s
    (fun j => (placed s v).response (placed j ![axis a]) Q) (fun d hd => by
      have outside := placed_outside s v (offset s d.val)
        (by simpa [relative_offset, Nat.mod_eq_of_lt d.isLt] using hd)
      rw [field_response, outside]
      cases axis a <;> simp [Pauli.phase])
  simpa only [bond, field] using commutator_row (Q := Q) (by omega) p (placed s v)

/-- The original Hamiltonian tested on a maximal interval has the sum of its
open bonds and site fields in that window, with the original ring's Pauli
coefficients. Both ends of the window can cross the chosen ring origin. -/
theorem maximal_window {N n} (hN : 2 * (n + 2) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 2) (hamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 2)) (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 1)) ≠ .I) :
    (∑ a, ∑ b, (p.J a b : ℂ) * ∑ d : Fin (n + 1),
      (placed s v).response (placed (offset s d.val) ![axis a, axis b]) Q) +
    (∑ a, (p.b a : ℂ) * ∑ d : Fin (n + 2),
      (placed s v).response (placed (offset s d.val) ![axis a]) Q) = 0 := by
  rw [← maximal_window_coefficient hN p hQ.1 s v hl hr, hQ.2.lie_eq, PauliWord.coeff_zero]

private theorem trim_bond_sum (n : ℕ) (f : Fin (n + 2) → ℂ)
    (mid : ∀ i, 0 < i.val → i.val < n + 1 → f i = 0) :
    ∑ i, f i = f 0 + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have z : ∑ i : Fin n, f i.castSucc.succ = 0 := Finset.sum_eq_zero fun i _ =>
    mid _ (by simp) (by change i.val + 1 < n + 1; omega)
  rw [z, zero_add]
  rfl

/-- On a full probe of the allowed range, the two end bonds and the site
fields suffice once all maximal coefficients with an interior gap vanish. -/
theorem maximal_end_row {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3)) (full : ∀ i, v i ≠ .I)
    (gap : ∀ u : PauliWord (n + 3), u 0 ≠ .I → u (Fin.last (n + 2)) ≠ .I →
      (∃ i, u i = .I) → (placed s u).coeff Q = 0) :
    (∑ a, ∑ b, (p.J a b : ℂ) * ((placed s v).response (placed s ![axis a, axis b]) Q +
      (placed s v).response (placed (offset s (n + 1)) ![axis a, axis b]) Q)) +
    (∑ a, (p.b a : ℂ) * ∑ d : Fin (n + 3),
      (placed s v).response (placed (offset s d.val) ![axis a]) Q) = 0 := by
  have trim (a b : Fin 3) := trim_bond_sum n (fun d =>
    (placed s v).response (placed (offset s d.val) ![axis a, axis b]) Q)
    (fun d hl hr => interior_bond_zero (by omega) s v full d.castSucc hl (by change d.val + 1 < n + 2; omega)
      _ _ (XYZZeroField.axis_ne_I _) (XYZZeroField.axis_ne_I _) Q gap)
  simpa only [trim, Fin.val_zero, Fin.val_last, Chain.offset_zero] using
    maximal_window (n := n + 1) hN p hQ s v (full _) (full _)

theorem field_input_nonidentity (x a : Pauli) (hz : x.phase a - a.phase x ≠ 0) :
    x.combine a ≠ .I := by
  cases a <;> cases x <;> simp_all [Pauli.phase, Pauli.combine]

/-- The coefficient one site beyond the range of an arbitrary candidate. -/
theorem extension_end_coefficient {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2))
    (s : Fin N) (v : PauliWord (n + 3)) (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 2)) ≠ .I) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ =
    ∑ a, ∑ b, (p.J a b : ℂ) * ((placed s v).response (placed s ![axis a, axis b]) Q +
      (placed s v).response (placed (offset s (n + 1)) ![axis a, axis b]) Q) := by
  let w := placed s v
  let last := offset s (n + 2)
  have room : n + 3 ≤ N := by omega
  have val₀ : w s ≠ .I := by
    have e : w s = v 0 := by simpa [w] using placed_at s v room 0
    rwa [e]
  have val₁ : w last ≠ .I := fun e => hr ((placed_at s v room (Fin.last (n + 2))).symm.trans e)
  have vanish (u : PauliWord N) (a : u s ≠ .I) (b : u last ≠ .I) : u.coeff Q = 0 :=
    PauliWord.coeff_eq_zero_of_not_within hQ _ (far_pair (by omega) s u a b)
  have field (a : Fin 3) (d : Fin N) : w.response (placed d ![axis a]) Q = 0 := by
    rw [field_response]
    by_cases hz : (w d).phase (axis a) - (axis a).phase (w d) = 0
    · rw [hz, zero_mul]
    have keep (i : Fin N) (hi : w i ≠ .I) : w.combine (placed d ![axis a]) i ≠ .I := by
      change (w i).combine (placed d ![axis a] i) ≠ .I
      rw [one_site_letters]
      split
      · rename_i e; subst i; exact field_input_nonidentity _ _ hz
      · rwa [combine_I]
    rw [vanish _ (keep s val₀) (keep last val₁), mul_zero]
  have trim (a b : Fin 3) := trim_bond_sum n (fun d =>
      w.response (placed (offset s d.val) ![axis a, axis b]) Q) (fun d dl dr => by
    let j := offset s d.val
    have separate (e : ℕ) (lo : 0 < e) (hi : e < n + 2) :
        s ≠ offset s e ∧ last ≠ offset s e := by
      constructor
      · simpa using (offset_injective s (by omega : 0 < N) (by omega : e < N)).not.mpr
          (by omega : 0 ≠ e)
      · exact (offset_injective s (by omega) (by omega)).not.mpr (by omega)
    have one := separate d.val dl (by omega)
    have two := separate (d.val + 1) (by omega) (by omega)
    rw [bond_response (by omega)]
    have z := vanish (w.combine (placed j ![axis a, axis b])) (by
      simpa [PauliWord.combine, bond_letters (by omega : 2 ≤ N), j, offset_add,
        one.1, two.1, combine_I] using val₀) (by
      simpa [PauliWord.combine, bond_letters (by omega : 2 ≤ N), j, offset_add,
        one.2, two.2, combine_I] using val₁)
    rw [z, mul_zero])
  have row := maximal_window_coefficient (n := n + 1) hN p
    (Chain.rangeLE_mono (by omega : n + 2 ≤ n + 3) hQ) s v hl hr
  change w.coeff ⁅hamiltonian .periodic p N, Q⁆ = (∑ a, ∑ b, _ * ∑ d : Fin (n + 2),
    w.response (placed (offset s d.val) ![axis a, axis b]) Q) +
    (∑ a, _ * ∑ d : Fin (n + 3), w.response (placed (offset s d.val) ![axis a]) Q) at row
  simpa only [field, Finset.sum_const_zero, mul_zero, add_zero, trim, Fin.val_zero,
    Fin.val_last, Chain.offset_zero] using row

/-- At one site beyond the allowed range, a nonzero field response cannot
erase an endpoint, and an interior bond cannot touch either endpoint.
Only the two extensions by one bond remain in the physical row. -/
theorem extension_end_row {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 2) (hamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3)) (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 2)) ≠ .I) :
    ∑ a, ∑ b, (p.J a b : ℂ) * ((placed s v).response (placed s ![axis a, axis b]) Q +
      (placed s v).response (placed (offset s (n + 1)) ![axis a, axis b]) Q) = 0 := by
  rw [← extension_end_coefficient hN p hQ.1 s v hl hr, hQ.2.lie_eq, PauliWord.coeff_zero]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
