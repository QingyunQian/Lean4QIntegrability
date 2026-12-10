module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.RestrictedTransfer
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterLog
public import Lean4QIntegrability.Core.Lattice.Locality
import Mathlib.Order.Interval.Finset.Fin

/-! At a regular cut, consecutive marked bonds fit into a single window.
A gap separates the remaining possibilities into two ordered, disjoint groups. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Chain (shift)
open PowerSeries

/-- Both endpoints of each allowed open-chain bond belong to the same window. -/
def BondsInWindow {n k : ℕ} (S : Finset (Fin (n + 1))) (start : Fin (n + 1))
    (room : k + 1 ≤ n + 1) : Prop :=
  ∀ i : Fin n, i.succ ∈ S → ∃ a b : Fin (k + 1),
    shift start room a = i.castSucc ∧ shift start room b = i.succ

/-- A consecutive set of at most k allowed bonds acts on at most k+1 sites.
A missing bond strictly between the extreme marked sites supplies an ordered split. -/
theorem window_or_separated_of_cut {n k : ℕ} (S : Finset (Fin (n + 1))) (cut : 0 ∉ S)
    (small : S.card ≤ k) (room : k + 1 ≤ n + 1) :
    (∃ start, BondsInWindow S start room) ∨ ∃ A B : Finset (Fin (n + 1)),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
        ∀ x ∈ A, ∀ y ∈ B, x.val + 1 < y.val := by
  classical
  by_cases occupied : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp occupied]
    exact Or.inl ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  let lo := S.min' occupied
  let hi := S.max' occupied
  have hlo : lo ∈ S := S.min'_mem occupied
  have hhi : hi ∈ S := S.max'_mem occupied
  by_cases interval : Finset.Icc lo hi ⊆ S
  · left
    have length := (Finset.card_le_card interval).trans small
    rw [Fin.card_Icc] at length
    have pos : 0 < lo.val := by
      by_contra! h
      have z : lo = 0 := Fin.ext (show lo.val = 0 by omega)
      exact cut (z ▸ hlo)
    let start : Fin (n + 1) := ⟨lo.val - 1, by have := lo.isLt; omega⟩
    refine ⟨start, fun i h => ?_⟩
    have lower : lo.val ≤ i.val + 1 := S.min'_le _ h
    have upper : i.val + 1 ≤ hi.val := S.le_max' _ h
    let a : Fin (k + 1) := ⟨i.val - start.val, by dsimp [start]; omega⟩
    let b : Fin (k + 1) := ⟨i.val + 1 - start.val, by dsimp [start]; omega⟩
    refine ⟨a, b, Fin.ext ?_, Fin.ext ?_⟩ <;>
      simp only [Chain.shift_apply, Chain.offset_val, Fin.val_castSucc, Fin.val_succ] <;>
      dsimp [start, a, b] <;> rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)] <;> omega
  · right
    obtain ⟨gap, ingap, missing⟩ := Finset.not_subset.mp interval
    obtain ⟨lg, gh⟩ := Finset.mem_Icc.mp ingap
    have ltgap : lo < gap := lt_of_le_of_ne lg (fun e => missing (e ▸ hlo))
    have gthi : gap < hi := lt_of_le_of_ne gh (fun e => missing (e ▸ hhi))
    let A := S.filter (· < gap)
    let B := S.filter (gap < ·)
    refine ⟨A, B, ⟨lo, Finset.mem_filter.mpr ⟨hlo, ltgap⟩⟩,
      ⟨hi, Finset.mem_filter.mpr ⟨hhi, gthi⟩⟩, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ l r =>
        (Finset.mem_filter.mp l).2.not_gt (Finset.mem_filter.mp r).2
    · ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      by_cases h : i ∈ S
      · have : i ≠ gap := fun e => missing (e ▸ h)
        rcases this.lt_or_gt with a | b <;> simp [*]
      · simp [h]
    · intro x hx y hy
      have l : x.val < gap.val := (Finset.mem_filter.mp hx).2
      have r : gap.val < y.val := (Finset.mem_filter.mp hy).2
      omega

/-- Embedding in a fixed set of sites is multiplicative as well as complex linear. -/
noncomputable def windowEmbed {m N} (e : Fin m ↪ Fin N) : Op Spin (Fin m) →ₐ[ℂ] Op Spin (Fin N) :=
  AlgHom.ofLinearMap (Op.embedLinear e) (Op.embed_one e) (Op.embed_mul e)

private theorem embed_swap_at {m N} (e : Fin m ↪ Fin N) (a b : Fin m) :
    windowEmbed e (swap (B := Spin) a b) = swap (e a) (e b) := by
  ext s t
  change Op.embed e (swap a b) s t = _
  rw [Op.embed_apply, swap_apply, swap_apply]
  have equiv :
      ((∀ i, (∀ j, e j ≠ i) → s i = t i) ∧ (s ∘ e) ∘ Equiv.swap a b = t ∘ e) ↔
        s ∘ Equiv.swap (e a) (e b) = t := by
    constructor
    · rintro ⟨off, on⟩
      funext i
      by_cases inside : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := inside
        simpa [Function.comp_def, e.injective.swap_apply] using congrFun on j
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (Ne.symm (not_exists.mp inside a)) (Ne.symm (not_exists.mp inside b))]
        exact off i (not_exists.mp inside)
    · intro eq
      refine ⟨fun i hi => ?_, funext fun j => ?_⟩
      · simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm (hi a)) (Ne.symm (hi b))] using congrFun eq i
      · simpa [Function.comp_def, e.injective.swap_apply] using congrFun eq (e j)
  split_ifs <;> tauto

/-- Restricting to any subset of bonds in a common window gives an entire
formal series over the window algebra, prior to taking logarithms. -/
theorem restrictedTransfer_in_window {n k : ℕ} {S T : Finset (Fin (n + 1))}
    (cut : 0 ∉ S) (sub : T ⊆ S) {start : Fin (n + 1)} {room : k + 1 ≤ n + 1}
    (inside : BondsInWindow S start room) :
    ∃ F : PowerSeries (Op Spin (Fin (k + 1))),
      PowerSeries.map (windowEmbed (shift start room)).toRingHom F = restrictedTransfer T := by
  classical
  let e := shift start room
  let φ := PowerSeries.map (windowEmbed e).toRingHom
  let factor (i : Fin n) : PowerSeries (Op Spin (Fin (n + 1))) :=
    if i.succ ∈ T then 1 + C (swap i.castSucc i.succ) * X else 1
  have liftFactor (i : Fin n) : ∃ f, φ f = factor i := by
    by_cases active : i.succ ∈ T
    · obtain ⟨a, b, ha, hb⟩ := inside i (sub active)
      use 1 + C (swap a b) * X
      simp [φ, e, factor, active, embed_swap_at, ha, hb]
    · exact ⟨1, by simp [factor, active]⟩
  choose f hf using liftFactor
  use (List.ofFn f).prod
  rw [restrictedTransfer_cut T (fun h => cut (sub h))]
  change φ (List.ofFn f).prod = (List.ofFn factor).prod
  rw [map_list_prod, List.map_ofFn]
  exact congrArg (fun w : Fin n → PowerSeries (Op Spin (Fin (n + 1))) => (List.ofFn w).prod) (funext hf)

/-- The noncommutative finite logarithm commutes with complex algebra maps. -/
theorem finiteLogCoeff_map {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (F : PowerSeries A) (n : ℕ) :
    finiteLogCoeff (PowerSeries.map φ.toRingHom F) n = φ (finiteLogCoeff F n) := by
  unfold finiteLogCoeff
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  calc
    _ = coeff n (PowerSeries.map φ.toRingHom ((F - 1) ^ (i + 1))) := by
      rw [map_pow (PowerSeries.map φ.toRingHom), map_sub (PowerSeries.map φ.toRingHom),
        map_one (PowerSeries.map φ.toRingHom)]
    _ = _ := rfl

/-- Every restricted logarithm coefficient for a subset of the marked bonds
comes from the same window, including all products in its finite expansion. -/
theorem finiteLogCoeff_in_window {n k : ℕ} {S T : Finset (Fin (n + 1))}
    (cut : 0 ∉ S) (sub : T ⊆ S) {start : Fin (n + 1)} {room : k + 1 ≤ n + 1}
    (inside : BondsInWindow S start room) (order : ℕ) :
    ∃ B : Op Spin (Fin (k + 1)), Op.embed (shift start room) B = finiteLogCoeff (restrictedTransfer T) order := by
  obtain ⟨F, eq⟩ := restrictedTransfer_in_window cut sub inside
  exact ⟨finiteLogCoeff F order, by rw [← eq, finiteLogCoeff_map]; rfl⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
