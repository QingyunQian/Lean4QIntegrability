module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
import Lean4QIntegrability.Knowledge.Pauli.Window

/-! On a sufficiently large ring each word at exact range k has a unique
marked window of that length. This identifies the top coordinates of sums
of arbitrary site-dependent densities without translation averaging. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
namespace LocalCoordinates

open Chain (offset shift)
open Module

variable {α : Type*} {d N m : ℕ}

noncomputable def place (unit : α) (j : Fin N) (hm : m ≤ N) (v : Fin m → α) : Fin N → α :=
  Function.extend (shift j hm) v (fun _ => unit)

theorem place_on (unit : α) (j : Fin N) (hm : m ≤ N) (v : Fin m → α) (i : Fin m) :
    place unit j hm v (offset j i.val) = v i :=
  (shift j hm).injective.extend_apply _ _ i

theorem place_off (unit : α) (j : Fin N) (hm : m ≤ N) (v : Fin m → α) {i : Fin N}
    (hi : i ∉ Set.range (shift j hm)) : place unit j hm v i = unit :=
  Function.extend_apply' _ _ _ hi

private theorem eq_place {unit : α} {w : Fin N → α} (j : Fin N) (hm : m ≤ N)
    (support : ∀ i, w i ≠ unit → ∃ p < m, i = offset j p) :
    w = place unit j hm (w ∘ shift j hm) := by
  funext i
  by_cases hit : i ∈ Set.range (shift j hm)
  · obtain ⟨p, rfl⟩ := hit
    exact (place_on unit j hm (w ∘ shift j hm) p).symm
  · rw [place_off _ _ _ _ hit]
    by_contra active
    obtain ⟨p, hp, rfl⟩ := support i active
    exact hit ⟨⟨p, hp⟩, rfl⟩

private theorem marks_in_interval {i s : Fin N} {k a b : ℕ} (size : 2 * (m + 1) ≤ N)
    (length : k ≤ m + 1) (ha : a < k) (hb : b < k)
    (first : i = offset s a) (last : offset i m = offset s b) : k = m + 1 ∧ a = 0 := by
  rw [first, offset_add] at last
  have eq := (offset_injective s (by omega : a + m < N) (by omega : b < N)).mp last
  omega

private theorem within_of_marked {unit : α} {w : Fin N → α} {k : ℕ}
    (size : 2 * (m + 1) ≤ N) (short : k ≤ m + 1)
    (i : Fin N) (left : w i ≠ unit) (right : w (offset i m) ≠ unit)
    (h : Within unit w k) : k = m + 1 := by
  rcases h with allId | ⟨s, hs⟩
  · exact (left (allId i)).elim
  obtain ⟨a, ha, first⟩ := hs i left
  obtain ⟨b, hb, last⟩ := hs _ right
  exact (marks_in_interval size short ha hb first last).1

/-- Only one start can contribute a word with both endpoints marked. -/
private theorem unique_window {unit : α} (s t : Fin N) (size : 2 * (m + 1) ≤ N)
    (w v : Fin (m + 1) → α) (left : w 0 ≠ unit) (right : w (Fin.last m) ≠ unit)
    (eq : place unit s (by omega) w = place unit t (by omega) v) : s = t := by
  have hit (a : Fin (m + 1)) (active : w a ≠ unit) :
      ∃ b : Fin (m + 1), offset s a.val = offset t b.val := by
    by_contra! no
    apply active
    have e := congrFun eq (offset s a.val)
    rw [place_on, place_off _ _ _ _ (by rintro ⟨b, hb⟩; exact no b hb.symm)] at e
    exact e
  obtain ⟨a, ha⟩ := hit 0 left
  obtain ⟨b, hb⟩ := hit (Fin.last m) right
  simp only [Fin.val_zero, Chain.offset_zero] at ha
  have az := (marks_in_interval size le_rfl a.isLt b.isLt ha hb).2
  simpa only [az, Chain.offset_zero] using ha

variable (b : Basis α ℂ (Matrix (Fin d) (Fin d) ℂ))

/-- The placed coefficient of a site-dependent sum reads the original density
at the marked start. No invariance under site translations is assumed. -/
theorem coeff_density_sum {unit : α} (hu : b unit = 1) (s : Fin N) (size : 2 * (m + 1) ≤ N)
    (v : Fin (m + 1) → α) (left : v 0 ≠ unit) (right : v (Fin.last m) ≠ unit)
    (A : Fin N → Op (Fin d) (Fin (m + 1))) :
    coeff b (place unit s (by omega) v) (∑ t, Op.embed (shift t (by omega)) (A t)) = coeff b v (A s) := by
  classical
  have : Finite α := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite α
  have fits : m + 1 ≤ N := by omega
  have single (t : Fin N) (u : Fin (m + 1) → α) :
      Op.embed (shift t fits) (word b u) = word b (place unit t fits u) :=
    embed_word b (shift t fits) hu u (place unit t fits u) (place_on unit t fits u)
      (fun _ hi => place_off unit t fits u hi)
  have read (t : Fin N) : coeff b (place unit s (by omega) v) (Op.embed (shift t (by omega)) (A t)) =
      if t = s then coeff b v (A t) else 0 := by
    rw [← reconstruct b (A t), Op.embed_sum, map_sum]
    simp only [Op.embed_smul, map_smul, single, coeff_word]
    by_cases same : t = s
    · subst t
      have eq (w : Fin (m + 1) → α) : place unit s (by omega) w = place unit s (by omega) v ↔ w = v := by
        refine ⟨fun h => funext (fun a => ?_), congrArg _⟩
        simpa only [place_on] using congrFun h (offset s a.val)
      simp [eq, map_sum, map_smul]
    · have diff (w : Fin (m + 1) → α) : place unit t (by omega) w ≠ place unit s (by omega) v :=
        fun e => same (unique_window s t size v w left right e.symm).symm
      simp [diff, same]
  rw [map_sum]
  simp [read]

/-- Vanishing of all marked coordinates is exactly a one-step drop in range. -/
theorem range_drop_iff {unit : α} (hu : b unit = 1) (size : 2 * (m + 1) ≤ N)
    (Q : Op (Fin d) (Fin N)) (localQ : Q ∈ Chain.rangeLE (Fin d) .periodic N (m + 1)) :
    Q ∈ Chain.rangeLE (Fin d) .periodic N m ↔
      ∀ s (v : Fin (m + 1) → α), v 0 ≠ unit → v (Fin.last m) ≠ unit →
        coeff b (place unit s (by omega) v) Q = 0 := by
  rw [mem_range_iff b hu]
  constructor
  · intro vanish s v left right
    apply vanish
    intro short
    have left' : place unit s (by omega) v s ≠ unit := by
      simpa only [Fin.val_zero, Chain.offset_zero, place_on] using
        (show place unit s (by omega) v (offset s (0 : Fin (m + 1)).val) ≠ unit by rwa [place_on])
    have right' : place unit s (by omega) v (offset s m) ≠ unit := by
      change place unit s _ v (offset s (Fin.last m).val) ≠ unit
      rwa [place_on]
    have eq := within_of_marked size (by omega : m ≤ m + 1) s left' right' short
    omega
  · intro top w notShort
    by_cases fits : Within unit w (m + 1)
    · rcases fits with allId | ⟨s, support⟩
      · exact (notShort (Or.inl allId)).elim
      let v := w ∘ shift s (by omega : m + 1 ≤ N)
      have left : v 0 ≠ unit := by
        intro zero
        apply notShort
        refine Or.inr ⟨offset s 1, fun i active => ?_⟩
        obtain ⟨p, hp, rfl⟩ := support i active
        cases p with
        | zero => exact (active zero).elim
        | succ p => exact ⟨p, by omega, by rw [offset_add, Nat.add_comm]⟩
      have right : v (Fin.last m) ≠ unit := by
        intro zero
        apply notShort
        refine Or.inr ⟨s, fun i active => ?_⟩
        obtain ⟨p, hp, rfl⟩ := support i active
        obtain lt | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hp)
        · exact ⟨p, lt, rfl⟩
        · exact (active zero).elim
      exact (congrArg (fun x => coeff b x Q) (eq_place s (by omega) support)).trans (top _ v left right)
    · exact (mem_range_iff b hu _ _).mp localQ w fits

end LocalCoordinates
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
