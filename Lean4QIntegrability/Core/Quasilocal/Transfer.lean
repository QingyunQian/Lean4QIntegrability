module

public import Lean4QIntegrability.Core.Physical.HilbertSchmidt
public import Lean4QIntegrability.Core.Quasilocal.Density
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

@[expose] public section

namespace Lean4QIntegrability.PhysicalChainFamily

variable (H : PhysicalChainFamily .periodic)

/-- The witness conditions of `QL` with the representatives and constants specified. -/
def DensityExpansion (A : H.OperatorFamily) (B : ℕ) (K ρ : ℝ) (d : H.DensityFamily) : Prop :=
  0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ H.DensityConverges d ∧
  (∀ L (hL : L ∈ H.sizes), B ≤ L →
    H.translationAverage L hL (H.centeredPerSite A L hL) = H.centeredPerSite A L hL) ∧
  (∀ L (hL : L ∈ H.sizes), B ≤ L → ∀ r (hr : r < L / 2),
    Physical.hsSquared (H.embedDensity L hL r hr (d r L hL)) ≤ K * ρ ^ r) ∧
  ∀ L (hL : L ∈ H.sizes), B ≤ L →
    Physical.hsSquared
      (H.centeredPerSite A L hL - H.translationAverage L hL (H.densitySum d L hL)) ≤
        K * ρ ^ (L / 2)

theorem ql_iff_densityExpansion (A : H.OperatorFamily) :
    H.QL A ↔ ∃ B K ρ d, H.DensityExpansion A B K ρ d := Iff.rfl

/-- Match the physical operators layer by layer after increasing the radius by one.
The last old layer has no matching radius at this length. -/
def ShiftedDensities (d d' : H.DensityFamily) : Prop :=
  (∀ L hL (h : 0 < L / 2), H.embedDensity L hL 0 h (d' 0 L hL) = 0) ∧
  ∀ L hL r (hr : r + 1 < L / 2),
    H.embedDensity L hL (r + 1) hr (d' (r + 1) L hL) =
      H.embedDensity L hL r (by omega) (d r L hL)

private theorem shifted_sum {E : Type*} [AddCommMonoid E] {R : ℕ} (pos : 0 < R)
    (f g : Fin R → E) (zero : g ⟨0, pos⟩ = 0)
    (step : ∀ r (hr : r + 1 < R), g ⟨r + 1, hr⟩ = f ⟨r, by omega⟩) :
    (∑ i, g i) + f ⟨R - 1, by omega⟩ = ∑ i, f i := by
  cases R with
  | zero => omega
  | succ R =>
    change g 0 = 0 at zero
    rw [Fin.sum_univ_succ g, Fin.sum_univ_castSucc f, zero, zero_add]
    exact congrArg (· + f (Fin.last R)) (Finset.sum_congr rfl (fun i _ => step i.val (by omega)))

variable {H} {A : H.OperatorFamily} {d d' : H.DensityFamily} {K ρ : ℝ} {B : ℕ}

theorem ShiftedDensities.sum (shift : H.ShiftedDensities d d')
    (L : ℕ) (hL : L ∈ H.sizes) (pos : 0 < L / 2) :
    H.densitySum d' L hL +
      H.embedDensity L hL (L / 2 - 1) (by omega) (d (L / 2 - 1) L hL) = H.densitySum d L hL :=
  shifted_sum pos
    (fun r => H.embedDensity L hL r.val r.isLt (d r.val L hL))
    (fun r => H.embedDensity L hL r.val r.isLt (d' r.val L hL))
    (shift.1 L hL pos) (shift.2 L hL)

/-- The decay factor survives a one-site increase in radius. The dropped layer
at radius `L / 2 - 1` enters the remainder after translation averaging. -/
theorem DensityExpansion.shift (h : H.DensityExpansion A B K ρ d)
    (invariant : ∀ L hL, H.ShiftInvariant L hL)
    (shift : H.ShiftedDensities d d') (converges : H.DensityConverges d') :
    H.DensityExpansion A (max B 2) (4 * K / ρ) ρ d' := by
  obtain ⟨hK, hρ, decay, _, fixed, layers, rest⟩ := h
  have pos : 0 < 4 * K / ρ := by positivity
  have scale (r : ℕ) : (4 * K / ρ) * ρ ^ (r + 1) = 4 * (K * ρ ^ r) := by
    rw [pow_succ]
    field_simp
  refine ⟨pos, hρ, decay, converges,
    fun L hL large => fixed L hL ((le_max_left _ _).trans large), ?_, ?_⟩
  · intro L hL large r hr
    cases r with
    | zero =>
      rw [shift.1 L hL hr]
      simpa [Physical.hsSquared, Physical.normalizedTrace] using pos.le
    | succ r =>
      rw [shift.2 L hL r hr, scale]
      refine (layers L hL ((le_max_left _ _).trans large) r (by omega)).trans ?_
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro L hL large
    have big : B ≤ L := (le_max_left _ _).trans large
    have posR : 0 < L / 2 := by omega
    let r := L / 2 - 1
    have fit : r < L / 2 := by unfold r; omega
    have next : r + 1 = L / 2 := Nat.sub_add_cancel posR
    let last := H.embedDensity L hL r fit (d r L hL)
    let error := H.centeredPerSite A L hL - H.translationAverage L hL (H.densitySum d L hL)
    have split : H.centeredPerSite A L hL - H.translationAverage L hL (H.densitySum d' L hL) =
        error + H.translationAverage L hL last := by
      unfold error last r
      rw [← shift.sum L hL posR, H.translationAverage_add]
      abel
    have tail := (H.hsSquared_translationAverage_le L hL (invariant L hL) last).trans
      (layers L hL big r fit)
    have old : Physical.hsSquared error ≤ K * ρ ^ r :=
      (rest L hL big).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ.le decay.le fit.le) hK.le)
    rw [split, ← next, scale]
    refine (Physical.hsSquared_add_le _ _).trans ?_
    calc
      _ ≤ 2 * (K * ρ ^ r + K * ρ ^ r) := by gcongr
      _ = 4 * (K * ρ ^ r) := by ring

/-- A fixed finite number of one-step enlargements preserves the decay factor
when each step matches the compressed layers and gives convergent representatives. -/
theorem DensityExpansion.shift_iterate {f : ℕ → H.DensityFamily} (c : ℕ)
    (h : H.DensityExpansion A B K ρ (f 0))
    (invariant : ∀ L hL, H.ShiftInvariant L hL)
    (steps : ∀ i, i < c → H.ShiftedDensities (f i) (f (i + 1)))
    (converges : ∀ i, i < c → H.DensityConverges (f (i + 1))) :
    H.DensityExpansion A (max B 2) ((4 / ρ) ^ c * K) ρ (f c) := by
  induction c with
  | zero =>
    obtain ⟨hK, hρ, decay, conv, fixed, layers, rest⟩ := h
    rw [pow_zero, one_mul]
    exact ⟨hK, hρ, decay, conv, fun L hL hl => fixed L hL ((le_max_left _ _).trans hl),
      fun L hL hl => layers L hL ((le_max_left _ _).trans hl),
      fun L hL hl => rest L hL ((le_max_left _ _).trans hl)⟩
  | succ c ih =>
    have prev := ih (fun i hi => steps i (by omega)) (fun i hi => converges i (by omega))
    have next := prev.shift invariant (steps c (Nat.lt_succ_self c))
      (converges c (Nat.lt_succ_self c))
    rw [max_assoc, max_self, show 4 * ((4 / ρ) ^ c * K) / ρ = (4 / ρ) ^ (c + 1) * K by
      rw [pow_succ]
      ring] at next
    exact next

end Lean4QIntegrability.PhysicalChainFamily
