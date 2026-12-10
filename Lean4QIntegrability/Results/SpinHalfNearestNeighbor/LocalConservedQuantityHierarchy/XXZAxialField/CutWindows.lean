module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RestrictedCut

/-! If all marked bonds lie in a window, the entire restricted transfer series
lifts to the same window, including every coefficient of its finite logarithm. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin windowEmbed BondsInWindow finiteLogCoeff)
open Chain (shift)

private theorem localGate_lift {n k : ℕ} (q : ℂ) (i : Fin n) (start : Fin (n + 1))
    (room : k + 1 ≤ n + 1) (a b : Fin (k + 1))
    (ha : shift start room a = i.castSucc) (hb : shift start room b = i.succ) :
    ∃ F : PowerSeries (Op Spin (Fin (k + 1))),
      PowerSeries.map (windowEmbed (shift start room)).toRingHom F =
        PowerSeries.map (windowEmbed (cutBond i)).toRingHom (localGateSeries q) := by
  have ab : a ≠ b := by
    rintro rfl
    have := ha.symm.trans hb
    simp [Fin.ext_iff] at this
  let e : Fin 2 ↪ Fin (k + 1) := ⟨![a,b], by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all⟩
  have eq : e.trans (shift start room) = cutBond i := by
    apply Function.Embedding.ext
    intro x
    fin_cases x
    · exact ha
    · exact hb
  use PowerSeries.map (windowEmbed e).toRingHom (localGateSeries q)
  apply PowerSeries.ext
  intro m
  change Op.embed (shift start room) (Op.embed e (PowerSeries.coeff m (localGateSeries q))) =
    Op.embed (cutBond i) (PowerSeries.coeff m (localGateSeries q))
  rw [Op.embed_embed, eq]

/-- Every restricted row built from bonds in one window is an embedded series,
so its coefficients can use the same physical support at every order. -/
theorem restrictedSeries_in_window {n k : ℕ} {S T : Finset (Fin (n + 1))}
    (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (cut : 0 ∉ S) (sub : T ⊆ S)
    {start : Fin (n + 1)} {room : k + 1 ≤ n + 1} (inside : BondsInWindow S start room) :
    ∃ F : PowerSeries (Op Spin (Fin (k + 1))),
      PowerSeries.map (windowEmbed (shift start room)).toRingHom F = restrictedSeries q T := by
  let φ := PowerSeries.map (windowEmbed (shift start room)).toRingHom
  let factor (i : Fin n) : PowerSeries (Op Spin (Fin (n + 1))) :=
    if i.succ ∈ T then PowerSeries.map (windowEmbed (cutBond i)).toRingHom (localGateSeries q) else 1
  have liftFactor (i : Fin n) : ∃ f, φ f = factor i := by
    by_cases active : i.succ ∈ T
    · obtain ⟨a, b, ha, hb⟩ := inside i (sub active)
      simpa only [factor, active, ite_true] using localGate_lift q i start room a b ha hb
    · exact ⟨1, by simp [factor, active]⟩
  choose f hf using liftFactor
  use (List.ofFn f).prod
  rw [restrictedSeries_cut q hq T (fun h => cut (sub h))]
  change φ (List.ofFn f).prod = (List.ofFn factor).prod
  rw [map_list_prod, List.map_ofFn]
  exact congrArg (fun w : Fin n → PowerSeries (Op Spin (Fin (n + 1))) => (List.ofFn w).prod) (funext hf)

/-- The finite logarithm of each subset of the marked bonds is supported in
the original fixed window, including at a periodic seam. -/
theorem finiteLogCoeff_in_window {n k : ℕ} {S T : Finset (Fin (n + 1))}
    (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (cut : 0 ∉ S) (sub : T ⊆ S)
    {start : Fin (n + 1)} {room : k + 1 ≤ n + 1} (inside : BondsInWindow S start room) (order : ℕ) :
    ∃ B : Op Spin (Fin (k + 1)),
      Op.embed (shift start room) B = finiteLogCoeff (restrictedSeries q T) order := by
  obtain ⟨F, eq⟩ := restrictedSeries_in_window q hq cut sub inside
  exact ⟨finiteLogCoeff F order, by rw [← eq, XXX.finiteLogCoeff_map]; rfl⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
