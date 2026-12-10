module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Basic
import Mathlib.Tactic.FinCases

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Chain (shift offset)
open HokkyoNonintegrability

variable {d m N : ℕ}

/-- Fix the spins outside the chosen bond to one basis label. -/
private noncomputable def fill (e : Fin 2 ↪ Fin N) (x : Fin d) (s : Fin 2 → Fin d) : Fin N → Fin d :=
  Function.extend e s (fun _ => x)

private theorem fill_on (e : Fin 2 ↪ Fin N) (x : Fin d) (s : Fin 2 → Fin d) (i : Fin 2) :
    fill e x s (e i) = s i := e.injective.extend_apply _ _ i

private theorem fill_off (e : Fin 2 ↪ Fin N) (x : Fin d) (s : Fin 2 → Fin d) {i : Fin N}
    (outside : i ∉ Set.range e) : fill e x s i = x := Function.extend_apply' _ _ _ outside

/-- Take the principal submatrix indexed by configurations with the fixed exterior. -/
private noncomputable def compress (e : Fin 2 ↪ Fin N) (x : Fin d) :
    Op (Fin d) (Fin N) →ₗ[ℂ] Op (Fin d) (Fin 2) where
  toFun A := A.submatrix (fill e x) (fill e x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem compress_embed_apply (e : Fin 2 ↪ Fin N) (x : Fin d) (f : Fin m ↪ Fin N)
    (A : Op (Fin d) (Fin m)) (s t : Fin 2 → Fin d) :
    compress e x (Op.embed f A) s t =
      if ∀ i, e i ∉ Set.range f → s i = t i then
        A (fill e x s ∘ f) (fill e x t ∘ f) else 0 := by
  change Op.embed f A (fill e x s) (fill e x t) = _
  rw [Op.embed_apply]
  congr 1
  apply propext
  constructor
  · intro h i hi
    simpa only [fill_on] using h (e i) (fun a ha => hi ⟨a, ha⟩)
  · intro h i hi
    by_cases inside : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := inside
      simpa only [fill_on] using h a (fun ⟨b, hb⟩ => hi b hb)
    · rw [fill_off _ _ _ inside, fill_off _ _ _ inside]

private theorem compress_same (e : Fin 2 ↪ Fin N) (x : Fin d) (A : Op (Fin d) (Fin 2)) :
    compress e x (Op.embed e A) = A := by
  ext s t
  rw [compress_embed_apply, ite_eq_left (fun i hi => (hi ⟨i, rfl⟩).elim)]
  congr 1 <;> funext i <;> exact fill_on _ _ _ _

/-- If the supported sites meet the chosen bond in at most site j, its compression
is a single-site operator, including the case of disjoint supports. -/
private theorem compress_of_overlap (e : Fin 2 ↪ Fin N) (x : Fin d) (f : Fin m ↪ Fin N)
    (A : Op (Fin d) (Fin m)) (j : Fin 2) (overlap : ∀ i, e i ∈ Set.range f → i = j) :
    compress e x (Op.embed f A) ∈ Chain.rangeLE (Fin d) .periodic 2 1 := by
  classical
  let p := shift j (by decide : 1 ≤ 2)
  have at_j (a : Fin 1) : p a = j := by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    apply Fin.ext
    simp [p]
    omega
  let keep (s : Fin 1 → Fin d) (i : Fin 2) := if i = j then s 0 else x
  let C := (compress e x (Op.embed f A)).submatrix keep keep
  have retr (s : Fin 2 → Fin d) (i : Fin 2) :
      keep (s ∘ p) i = if i = j then s j else x := by simp [keep, at_j, Function.comp_def]
  have same (s : Fin 2 → Fin d) : fill e x (keep (s ∘ p)) ∘ f = fill e x s ∘ f := by
    funext a
    change fill e x (keep (s ∘ p)) (f a) = fill e x s (f a)
    by_cases inside : f a ∈ Set.range e
    · obtain ⟨i, hi⟩ := inside
      have eq := overlap i ⟨a, hi.symm⟩
      rw [← hi, fill_on, fill_on, retr, ite_eq_left eq, eq]
    · rw [fill_off _ _ _ inside, fill_off _ _ _ inside]
  suffices eq : Op.embed p C = compress e x (Op.embed f A) by
    rw [← eq]
    exact Chain.embed_shift_mem_rangeLE (by decide : 1 ≤ 2) le_rfl (Finset.mem_univ j) C
  ext s t
  rw [Op.embed_apply, compress_embed_apply]
  by_cases off : ∀ i, (∀ a, p a ≠ i) → s i = t i
  · rw [ite_eq_left off]
    change compress e x (Op.embed f A) (keep (s ∘ p)) (keep (t ∘ p)) = _
    rw [compress_embed_apply, same, same]
    congr 1
    apply propext
    constructor
    · intro h i hi
      by_cases hj : i = j
      · subst i
        simpa [retr] using h j hi
      · exact off i (fun a => by rw [at_j]; exact Ne.symm hj)
    · intro h i hi
      rw [retr, retr]
      split_ifs with hj
      · simpa only [← hj] using h i hi
      · rfl
  · rw [ite_eq_right off, ite_eq_right]
    intro h
    apply off
    intro i omitSite
    apply h
    intro hi
    exact omitSite 0 ((at_j 0).trans (overlap i hi).symm)

private theorem compress_of_misses_endpoint (e : Fin 2 ↪ Fin N) (x : Fin d) (f : Fin m ↪ Fin N)
    (A : Op (Fin d) (Fin m)) (miss : ¬ (e 0 ∈ Set.range f ∧ e 1 ∈ Set.range f)) :
    compress e x (Op.embed f A) ∈ Chain.rangeLE (Fin d) .periodic 2 1 := by
  by_cases left : e 0 ∈ Set.range f
  · apply compress_of_overlap e x f A 0
    intro i hi
    fin_cases i
    · rfl
    · exact (miss ⟨left, hi⟩).elim
  · apply compress_of_overlap e x f A 1
    intro i hi
    fin_cases i
    · exact (left hi).elim
    · rfl

private theorem compress_range_one (e : Fin 2 ↪ Fin N) (x : Fin d) {A : Op (Fin d) (Fin N)}
    (one : A ∈ Chain.rangeLE (Fin d) .periodic N 1) :
    compress e x A ∈ Chain.rangeLE (Fin d) .periodic 2 1 := by
  induction one using Submodule.span_induction with
  | mem A hA =>
    rcases hA with hA | ⟨m, hm, short, k, _, C, rfl⟩
    · obtain rfl : A = 1 := hA
      rw [← Op.embed_one e, compress_same]
      exact Chain.one_mem_rangeLE
    · apply compress_of_misses_endpoint
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have eq : a = b := Fin.ext (by omega)
      exact (by decide : (0 : Fin 2) ≠ 1) (e.injective (ha.symm.trans (eq ▸ hb)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add A B _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a A _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha

/-- On a ring of at least three sites, only the directed bond starting at zero contains
both sites zero and one. For a two-site ring the reversed bond would contain them too. -/
private theorem other_bond_misses_endpoint (large : 3 ≤ N) (k : Fin N) (hk : k.val ≠ 0) :
    let two : 2 ≤ N := by omega
    let e := shift (⟨0, by omega⟩ : Fin N) two
    ¬ (e 0 ∈ Set.range (shift k two) ∧ e 1 ∈ Set.range (shift k two)) := by
  intro two e
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have left := congrArg Fin.val ha
  have right := congrArg Fin.val hb
  change (k.val + a.val) % N = (0 + (0 : Fin 2).val) % N at left
  change (k.val + b.val) % N = (0 + (1 : Fin 2).val) % N at right
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.zero_mod,
    Nat.mod_eq_of_lt (by omega : 1 < N)] at left right
  by_cases before : k.val + 1 < N
  · rw [Nat.mod_eq_of_lt (by omega)] at left
    omega
  · have last : k.val + 1 = N := by omega
    rcases (by omega : b.val = 0 ∨ b.val = 1) with zero | one
    · rw [zero, Nat.add_zero, Nat.mod_eq_of_lt k.isLt] at right
      omega
    · rw [one, last, Nat.mod_self] at right
      contradiction

/-- At every length from three onwards the full directed bond sum retains the
non-one-local part of its generating density. -/
public theorem periodic_bond_sum_not_range_one (hd : 0 < d) {h : Op (Fin d) (Fin 2)}
    (bond : h ∉ Chain.rangeLE (Fin d) .periodic 2 1) (large : 3 ≤ N) :
    Chain.translationSum .periodic (by omega : 2 ≤ N) h ∉
      Chain.rangeLE (Fin d) .periodic N 1 := by
  classical
  intro one
  let k₀ : Fin N := ⟨0, by omega⟩
  let e := shift k₀ (by omega : 2 ≤ N)
  let x : Fin d := ⟨0, hd⟩
  have whole := compress_range_one e x one
  simp only [Chain.translationSum, Boundary.starts, map_sum] at whole
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at whole
  change compress e x (Op.embed e h) + _ ∈ _ at whole
  rw [compress_same] at whole
  apply bond
  refine (Submodule.add_mem_iff_left _ ?_).mp whole
  apply Submodule.sum_mem
  intro k hk
  apply compress_of_misses_endpoint
  apply other_bond_misses_endpoint large k
  intro eq
  exact (Finset.mem_erase.mp hk).1 (Fin.ext eq)

/-- In Hokkyo's scope the least eventual range of the periodic Hamiltonian is two,
even if the set of allowed lengths has gaps. -/
public theorem interactionRange_two {H : ChainFamily .periodic} (scope : Applicable H) :
    NoHigherLocalCharges.IsInteractionRange H 2 := by
  obtain ⟨hd, unbounded, _, h, u, density, strict, inj, _⟩ := scope
  refine ⟨⟨2, fun N hN h₂ => ?_⟩, ?_⟩
  · rw [← density.2 N hN h₂]
    exact Chain.translationSum_mem_rangeLE h₂ le_rfl h
  · rintro t ⟨B, bound⟩
    by_contra! small
    obtain ⟨N, allowed, large⟩ := unbounded (max B 3)
    have one := Chain.rangeLE_mono (by omega : t ≤ 1) (bound N allowed (by omega))
    rw [← density.2 N allowed (by omega)] at one
    exact periodic_bond_sum_not_range_one (by omega) (density_not_range_one hd strict inj)
      (by omega) one

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
