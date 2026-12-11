module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.Displacement
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Twisting each spin-conserving matrix entry by its signed displacement
acts locally on short ring operators. Sufficient separation from the scale of
the ring makes this map multiplicative on pairs of such operators. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial

abbrev RingOp (N : ℕ) := Op (Fin 2) (Fin N)

def Neutral {N : ℕ} (Q : RingOp N) := ∀ s t, Q s t ≠ 0 → number s = number t

noncomputable def weight {N : ℕ} (z : ℂ) (s t : Config N) : ℂ :=
  if number s = number t then z ^ displacement s t else 0

noncomputable def twist {N : ℕ} (z : ℂ) : RingOp N →ₗ[ℂ] RingOp N where
  toFun Q s t := weight z s t * Q s t
  map_add' A B := by ext s t; exact mul_add _ _ _
  map_smul' c A := by ext s t; apply mul_left_comm

theorem twist_apply {N : ℕ} (z : ℂ) (Q : RingOp N) (s t : Config N) :
    twist z Q s t = (if number s = number t then z ^ displacement s t else 0) * Q s t := rfl

theorem twist_neutral {N : ℕ} (z : ℂ) (Q : RingOp N) : Neutral (twist z Q) := by
  intro s t h
  by_contra hn
  simp [twist_apply, hn] at h

/-- On an open block ordinary first moments suffice. Projecting each matrix to
its neutral part allows arbitrary decompositions of a neutral ring operator. -/
noncomputable def blockTwist {m : ℕ} (z : ℂ) (A : RingOp m) : RingOp m := fun s t =>
  if number s = number t then z ^ (moment s - moment t) * A s t else 0

theorem twist_embed {N m : ℕ} (j : Fin N) (fits : m ≤ N)
    (room : 2 * m ^ 2 < N) (z : ℂ) (A : RingOp m) :
    twist z (Op.embed (Chain.shift j fits) A) =
      Op.embed (Chain.shift j fits) (blockTwist z A) := by
  ext s t
  rw [twist_apply, Op.embed_apply, Op.embed_apply]
  split_ifs with h off off
  all_goals try simp_all only [mul_zero, zero_mul]
  · have eq := number_sub_restrict (Chain.shift j fits) off
    rw [displacement_restrict j fits room off h, blockTwist, ite_eq_left (by omega)]
  · have eq := number_sub_restrict (Chain.shift j fits) off
    rw [blockTwist, ite_eq_right (by omega)]

theorem twist_one {N : ℕ} (z : ℂ) : twist z (1 : RingOp N) = 1 := by
  ext s t
  by_cases same : s = t
  · subst t
    simp [twist_apply, displacement]
  · simp [twist_apply, same]

theorem twist_mem_range {N k : ℕ} (room : 2 * k ^ 2 < N) (z : ℂ) {Q : RingOp N}
    (loc : Q ∈ Chain.rangeLE (Fin 2) .periodic N k) :
    twist z Q ∈ Chain.rangeLE (Fin 2) .periodic N k := by
  induction loc using Submodule.span_induction with
  | mem A h =>
    rcases h with rfl | ⟨m, fits, small, j, hj, B, rfl⟩
    · rw [twist_one]; exact Chain.one_mem_rangeLE
    · rw [twist_embed j fits (lt_of_le_of_lt (by gcongr) room)]
      exact Chain.embed_shift_mem_rangeLE fits small hj _
  | zero => simp
  | add A B _ _ ha hb => exact map_add (twist z) A B ▸ Submodule.add_mem _ ha hb
  | smul c A _ ha => simpa only [map_smul] using (Submodule.smul_mem _ c ha)

private theorem local_band {N k : ℕ} (room : 2 * k ^ 2 < N) {Q : RingOp N}
    (loc : Q ∈ Chain.rangeLE (Fin 2) .periodic N k) :
    ∀ s t, number s = number t → Q s t ≠ 0 → |displacement s t| ≤ (k : ℤ) ^ 2 := by
  induction loc using Submodule.span_induction with
  | mem A h =>
    rcases h with rfl | ⟨m, fits, small, j, _, A, rfl⟩
    · intro s t _ nonzero
      have same : s = t := by simpa [Matrix.one_apply] using nonzero
      subst t
      simp [displacement]
    · intro s t neutral nonzero
      have off : ∀ i, (∀ a, Chain.shift j fits a ≠ i) → s i = t i := by
        by_contra bad
        exact nonzero (by rw [Op.embed_apply, ite_eq_right bad])
      rw [displacement_restrict j fits (lt_of_le_of_lt (by gcongr) room) off neutral]
      exact (abs_moment_sub_le _ _).trans (by exact_mod_cast Nat.pow_le_pow_left small 2)
  | zero => simp
  | add A B _ _ ha hb =>
    intro s t hn nz
    by_cases zero : A s t = 0
    · apply hb s t hn; simpa [zero] using nz
    · exact ha s t hn zero
  | smul c A _ ha =>
    intro s t hn nz
    apply ha s t hn; intro zero; simp [zero] at nz

theorem twist_invert {N : ℕ} {z : ℂ} (nz : z ≠ 0) {Q : RingOp N} (neutral : Neutral Q) :
    twist z⁻¹ (twist z Q) = Q := by
  ext s t
  by_cases nonzero : Q s t ≠ 0
  · simp [twist_apply, neutral s t nonzero, zpow_ne_zero _ nz]
  · simp [twist_apply, not_ne_iff.mp nonzero]

theorem twist_mul {N k l : ℕ} (room : 2 * (k ^ 2 + l ^ 2) < N) (z : ℂ) (nz : z ≠ 0)
    {A B : RingOp N} (ra : A ∈ Chain.rangeLE (Fin 2) .periodic N k)
    (rb : B ∈ Chain.rangeLE (Fin 2) .periodic N l) (na : Neutral A) (nb : Neutral B) :
    twist z (A * B) = twist z A * twist z B := by
  ext s t
  simp only [twist_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases az : A s u = 0
  · simp [az]
  by_cases bz : B u t = 0
  · simp [bz]
  have su := na s u az
  have ut := nb u t bz
  have ha := local_band (by omega : 2 * k ^ 2 < N) ra s u su az
  have hb := local_band (by omega : 2 * l ^ 2 < N) rb u t ut bz
  have hroom : 2 * ((k : ℤ)^2 + (l : ℤ)^2) < N := by exact_mod_cast room
  rw [ite_eq_left su, ite_eq_left ut, ite_eq_left (su.trans ut), displacement_add (u := u) (by omega), zpow_add₀ nz]
  ring

theorem twist_commute {N k l : ℕ} (room : 2 * (k ^ 2 + l ^ 2) < N) (z : ℂ) (nz : z ≠ 0)
    {A B : RingOp N} (ra : A ∈ Chain.rangeLE (Fin 2) .periodic N k)
    (rb : B ∈ Chain.rangeLE (Fin 2) .periodic N l) (na : Neutral A) (nb : Neutral B) (h : Commute A B) :
    Commute (twist z A) (twist z B) := by
  change _ * _ = _ * _
  rw [← twist_mul room z nz ra rb na nb, ← twist_mul (by omega) z nz rb ra nb na, h.eq]

theorem twist_hermitian {N k : ℕ} (room : 2 * k ^ 2 < N)
    {z : ℂ} (starZ : star z = z⁻¹) {A : RingOp N}
    (ra : A ∈ Chain.rangeLE (Fin 2) .periodic N k) (herm : A.IsHermitian) :
    (twist z A).IsHermitian := by
  ext s t
  have adj := herm.apply s t
  rw [Matrix.conjTranspose_apply, twist_apply, twist_apply]
  by_cases hn : number s = number t
  · rw [ite_eq_left hn, ite_eq_left hn.symm, star_mul, adj]
    by_cases zero : A s t = 0
    · simp [zero]
    have bound := local_band room ra s t hn zero
    have r : 2 * (k : ℤ)^2 < N := by exact_mod_cast room
    rw [displacement_reverse (by omega : 2 * |displacement s t| < (N : ℤ)), star_zpow₀, starZ]
    simp [mul_comm]
  · simp [hn, Ne.symm hn]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial
