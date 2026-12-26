module

public import Lean4QIntegrability.Knowledge.Pauli.Locality
public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointResponse
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin.OpenFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact lower bound on the open-chain range of `openCharge g z N (2 * m)`:
for `1 + g ≠ 0`, `1 - g ≠ 0`, and `N ≥ 2 * (2 * m + 2)`, we prove
`openCharge g z N (2 * m) ∉ Chain.rangeLE Spin .openFree N (2 * m + 1)`
by peeling off the auxiliary border `E_0` and the left bulk sites, evaluating the
base full-span component via the exact Jacobi cancellation between left- and
right-nested nearest-neighbor commutators, and evaluating the alternating X/Y–Z
Pauli front word. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin

open Matrix PowerSeries
open Lean4QIntegrability.SpinHalfNearestNeighbor
open XYZZeroField (Spin OpSeries place tail first coeff_place place_X
  physicalDerivative coeff_physicalDerivative checked checked_coeff checked_regular
  gateInverse gateTail split_gate parallelSeries parallelSeries_zero parallelSeries_one)

noncomputable section

private theorem coeff_smul_op {N : ℕ} (k : ℕ) (c : ℂ) (Q : OpSeries N) :
    coeff k (c • Q) = c • coeff k Q := by
  ext i j; simp [Matrix.smul_apply]

private theorem C_smul_op {N : ℕ} (c : ℂ) (X : Op Spin (Fin N)) :
    C (c • X) = c • C X := by
  ext r i j; by_cases hr : r = 0 <;> simp [coeff_C, hr]

private theorem pauliCoeff_sum {ι : Type*} {N : ℕ} (w : PauliWord N)
    (s : Finset ι) (f : ι → Op Spin (Fin N)) :
    w.coeff (∑ i ∈ s, f i) = ∑ i ∈ s, w.coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PauliWord.coeff_add, ih]

private theorem physicalDerivative_place {m N : ℕ} (e : Fin m ↪ Fin N) (F : OpSeries m) :
    physicalDerivative (place e F) = place e (physicalDerivative F) := by
  ext r s t
  simp only [coeff_physicalDerivative, coeff_place]
  exact congrFun (congrFun (map_nsmul (XYZZeroField.embedRing e) (r + 1) (coeff (r + 1) F)).symm s) t

private theorem commute_triple_coeff_eq {N k : ℕ} (A B : OpSeries N) (X : Op Spin (Fin N))
    (hcomm : ∀ r ≤ k, Commute (coeff r B) X) :
    coeff k (A * C X * B) = coeff k (A * B * C X) := by
  simp only [coeff_mul, Finset.sum_mul]
  calc ∑ p ∈ Finset.antidiagonal k,
        ∑ q ∈ Finset.antidiagonal p.1, coeff q.1 A * coeff q.2 (C X) * coeff p.2 B
      = ∑ p ∈ Finset.antidiagonal k, coeff p.1 A * X * coeff p.2 B := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (p.1, 0)]
        · simp [coeff_C]
        · intro q hq hne; have := Finset.mem_antidiagonal.mp hq
          simp [coeff_C, show q.2 ≠ 0 from fun h0 => hne (Prod.ext (by omega) h0)]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero p.1)) h
    _ = ∑ p ∈ Finset.antidiagonal k, coeff p.1 A * coeff p.2 B * X := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have := Finset.mem_antidiagonal.mp hp
        rw [mul_assoc, (hcomm p.2 (by omega)).symm.eq, ← mul_assoc]
    _ = ∑ p ∈ Finset.antidiagonal k,
        ∑ q ∈ Finset.antidiagonal p.1, coeff q.1 A * coeff q.2 B * coeff p.2 (C X) := by
        symm
        rw [Finset.sum_eq_single (k, 0)]
        · simp [coeff_C]
        · intro p hp hne; have := Finset.mem_antidiagonal.mp hp
          simp [coeff_C, show p.2 ≠ 0 from fun h0 => hne (Prod.ext (by omega) h0)]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) h

/-! ### Pauli coefficient helpers for embedded and prefixed operators -/

theorem coeff_embed_eq_zero_of_not_range {m N : ℕ} (e : Fin m ↪ Fin N)
    (B : Op Spin (Fin m)) (w : PauliWord N)
    (hmiss : ∃ i : Fin N, i ∉ Set.range e ∧ w i ≠ .I) :
    w.coeff (Op.embed e B) = 0 := by
  have hfull : B ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
  induction hfull using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨v, rfl⟩ := hM
    let w' : PauliWord N := fun i =>
      if h : ∃ a : Fin m, e a = i then v h.choose else .I
    have hinside (a : Fin m) : w' (e a) = v a := by
      have hex : ∃ b : Fin m, e b = e a := ⟨a, rfl⟩
      simp only [w', hex, ↓reduceDIte]
      exact congrArg v (e.injective hex.choose_spec)
    have houtside (i : Fin N) (hi : i ∉ Set.range e) : w' i = .I := by
      have hnex : ¬ ∃ a : Fin m, e a = i := fun ⟨a, ha⟩ => hi ⟨a, ha⟩
      simp [w', hnex]
    rw [PauliWord.embed_matrix e v w' hinside houtside, PauliWord.coeff_matrix]
    obtain ⟨i, hi, hwi⟩ := hmiss
    have hne : w ≠ w' := fun h => hwi (by rw [h, houtside i hi])
    simp [hne]
  | zero => simp
  | add _ _ _ _ ha hb => rw [Op.embed_add, PauliWord.coeff_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [Op.embed_smul, PauliWord.coeff_smul, ha, mul_zero]

private theorem coeff_tail_word {n : ℕ} (a : Pauli) (v : PauliWord n) (M : Op Spin (Fin n)) :
    PauliWord.coeff (Fin.cons a v : PauliWord (n + 1)) (Op.embed (Fin.succEmb n) M) =
      if a = .I then v.coeff M else 0 := by
  have hfull : M ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix n)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
  induction hfull using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨u, rfl⟩ := hB
    rw [PauliWord.embed_matrix (Fin.succEmb n) u (Fin.cons .I u)
      (fun i => by simp) (fun i hi => by
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact absurd ⟨j, rfl⟩ hi),
      PauliWord.coeff_matrix]
    by_cases ha : a = .I
    · subst ha
      simp only [↓reduceIte, PauliWord.coeff_matrix]
      have hiff : (Fin.cons Pauli.I v : PauliWord (n + 1)) = Fin.cons .I u ↔ v = u := by
        constructor
        · intro h; funext j; simpa using congrFun h j.succ
        · rintro rfl; rfl
      simp [hiff]
    · simp only [ha, ↓reduceIte]
      have hne : (Fin.cons a v : PauliWord (n + 1)) ≠ Fin.cons .I u := fun h =>
        ha (by simpa using congrFun h 0)
      simp [hne]
  | zero => simp
  | add _ _ _ _ ha hb => rw [Op.embed_add, PauliWord.coeff_add, PauliWord.coeff_add, ha, hb]; split_ifs <;> simp
  | smul _ _ _ ha => rw [Op.embed_smul, PauliWord.coeff_smul, PauliWord.coeff_smul, ha]; split_ifs <;> simp

/-- Order-preserving prefix embedding `Fin p ↪ Fin N` for `p ≤ N`. -/
def prefixEmb {p N : ℕ} (h : p ≤ N) : Fin p ↪ Fin N where
  toFun i := ⟨i.val, by have := i.isLt; omega⟩
  inj' _ _ eq := Fin.ext (by have := congrArg Fin.val eq; simpa using this)

/-- `A` acts only on the first `p` sites `{0, ..., p - 1}`. -/
def InPrefix {N : ℕ} (p : ℕ) (A : Op Spin (Fin N)) : Prop :=
  if h : p ≤ N then ∃ B : Op Spin (Fin p), A = Op.embed (prefixEmb h) B else True

theorem InPrefix.mono {N p q : ℕ} {A : Op Spin (Fin N)} (h : InPrefix p A) (hpq : p ≤ q) :
    InPrefix q A := by
  by_cases hq : q ≤ N
  · have hp : p ≤ N := le_trans hpq hq
    simp only [InPrefix, hp, ↓reduceDIte] at h
    obtain ⟨B, rfl⟩ := h
    simp only [InPrefix, hq, ↓reduceDIte]
    refine ⟨Op.embed (prefixEmb hpq) B, ?_⟩
    rw [Op.embed_embed]; rfl
  · simp [InPrefix, hq]

theorem InPrefix.zero {N p : ℕ} : InPrefix p (0 : Op Spin (Fin N)) := by
  by_cases h : p ≤ N
  · simp only [InPrefix, h, ↓reduceDIte]; exact ⟨0, (Op.embed_zero _).symm⟩
  · simp [InPrefix, h]

theorem InPrefix.one {N p : ℕ} : InPrefix p (1 : Op Spin (Fin N)) := by
  by_cases h : p ≤ N
  · simp only [InPrefix, h, ↓reduceDIte]; exact ⟨1, (Op.embed_one _).symm⟩
  · simp [InPrefix, h]

theorem InPrefix.add {N p : ℕ} {A B : Op Spin (Fin N)} (hA : InPrefix p A) (hB : InPrefix p B) :
    InPrefix p (A + B) := by
  by_cases h : p ≤ N
  · simp only [InPrefix, h, ↓reduceDIte] at hA hB ⊢
    obtain ⟨A', rfl⟩ := hA; obtain ⟨B', rfl⟩ := hB
    exact ⟨A' + B', (Op.embed_add _ _ _).symm⟩
  · simp [InPrefix, h]

theorem InPrefix.sub {N p : ℕ} {A B : Op Spin (Fin N)} (hA : InPrefix p A) (hB : InPrefix p B) :
    InPrefix p (A - B) := by
  by_cases h : p ≤ N
  · simp only [InPrefix, h, ↓reduceDIte] at hA hB ⊢
    obtain ⟨A', rfl⟩ := hA; obtain ⟨B', rfl⟩ := hB
    exact ⟨A' - B', (Op.embed_sub _ _ _).symm⟩
  · simp [InPrefix, h]

theorem InPrefix.mul {N p : ℕ} {A B : Op Spin (Fin N)} (hA : InPrefix p A) (hB : InPrefix p B) :
    InPrefix p (A * B) := by
  by_cases h : p ≤ N
  · simp only [InPrefix, h, ↓reduceDIte] at hA hB ⊢
    obtain ⟨A', rfl⟩ := hA; obtain ⟨B', rfl⟩ := hB
    exact ⟨A' * B', (Op.embed_mul _ _ _).symm⟩
  · simp [InPrefix, h]

theorem InPrefix.smul {N p : ℕ} (c : ℂ) {A : Op Spin (Fin N)} (hA : InPrefix p A) :
    InPrefix p (c • A) := by
  by_cases h : p ≤ N
  · simp only [InPrefix, h, ↓reduceDIte] at hA ⊢
    obtain ⟨A', rfl⟩ := hA
    exact ⟨c • A', (Op.embed_smul _ _ _).symm⟩
  · simp [InPrefix, h]

theorem InPrefix.nsmul {N p : ℕ} (k : ℕ) {A : Op Spin (Fin N)} (hA : InPrefix p A) :
    InPrefix p (k • A) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ k A]
  exact hA.smul _

theorem InPrefix.sum {ι : Type*} {N p : ℕ} {s : Finset ι} {f : ι → Op Spin (Fin N)}
    (hf : ∀ i ∈ s, InPrefix p (f i)) : InPrefix p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InPrefix.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem InPrefix.coeff_eq_zero {N p : ℕ} {A : Op Spin (Fin N)} (hA : InPrefix p A)
    (w : PauliWord N) {i : Fin N} (hi : p ≤ i.val) (hwi : w i ≠ .I) :
    w.coeff A = 0 := by
  have hp : p ≤ N := by have := i.isLt; omega
  simp only [InPrefix, hp, ↓reduceDIte] at hA
  obtain ⟨B, rfl⟩ := hA
  refine coeff_embed_eq_zero_of_not_range (prefixEmb hp) B w ⟨i, ?_, hwi⟩
  intro ⟨a, ha⟩
  have hv : a.val = i.val := congrArg Fin.val ha
  have := a.isLt
  omega

theorem InPrefix.commute_embed {N p m : ℕ} {A : Op Spin (Fin N)} (hA : InPrefix p A)
    (e : Fin m ↪ Fin N) (he : ∀ i : Fin m, p ≤ (e i).val) (B : Op Spin (Fin m)) :
    Commute A (Op.embed e B) := by
  by_cases hm : m = 0
  · subst hm
    have hB : B = (B Fin.elim0 Fin.elim0) • (1 : Op Spin (Fin 0)) := by
      ext s t; simp [Subsingleton.elim s Fin.elim0, Subsingleton.elim t Fin.elim0]
    rw [hB, Op.embed_smul, Op.embed_one]
    exact (Commute.one_right A).smul_right _
  · have hp : p ≤ N := by
      have := he ⟨0, by omega⟩; have := (e ⟨0, by omega⟩).isLt; omega
    simp only [InPrefix, hp, ↓reduceDIte] at hA
    obtain ⟨A', rfl⟩ := hA
    exact XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _
      (fun a b eq => by
        have hv : a.val = (e b).val := congrArg Fin.val eq
        have := he b; have := a.isLt; omega) _ _

/-- Light-cone prefix support: `coeff r F` acts only on `{0, ..., p + r - 1}`. -/
def PrefixSupported {N : ℕ} (p : ℕ) (F : OpSeries N) : Prop :=
  ∀ r : ℕ, InPrefix (p + r) (coeff r F)

theorem PrefixSupported.conj_bond {N p : ℕ} {F : OpSeries N} (hF : PrefixSupported p F)
    (e : Fin 2 ↪ Fin N) (G B : OpSeries 2) (hGB : G * B = 1) (hreg : constantCoeff G = 1)
    (hBreg : constantCoeff B = 1) (hbond : (e 1).val = (e 0).val + 1) :
    PrefixSupported p (place e G * F * place e B) := by
  intro r
  by_cases hr_lt : p + r ≤ N
  · have hterm (b : ℕ) (hb : b ≤ r) :
        InPrefix (p + r) (coeff (r - b) (place e G * C (coeff b F) * place e B)) := by
      by_cases hfit : (e 1).val < p + r
      · have he_in : ∀ (X : Op Spin (Fin 2)), InPrefix (p + r) (Op.embed e X) := by
          intro X
          simp only [InPrefix, hr_lt, ↓reduceDIte]
          let e' : Fin 2 ↪ Fin (p + r) :=
            { toFun := fun i => ⟨(e i).val, by fin_cases i <;> dsimp <;> omega⟩
              inj' := fun a b eq => e.injective (Fin.ext (by
                have := congrArg Fin.val eq; dsimp at this; exact this)) }
          refine ⟨Op.embed e' X, ?_⟩
          rw [Op.embed_embed]; rfl
        rw [coeff_mul]
        refine InPrefix.sum fun q hq => ?_
        rw [coeff_mul]
        simp only [Finset.sum_mul]
        refine InPrefix.sum fun s hs => ?_
        by_cases hs2 : s.2 = 0
        · rw [hs2, coeff_C, ite_eq_left rfl, coeff_place, coeff_place]
          exact ((he_in _).mul ((hF b).mono (by omega))).mul (he_in _)
        · simp only [coeff_C, hs2, ↓reduceIte, mul_zero, zero_mul]; exact InPrefix.zero
      · by_cases hrb : r - b = 0
        · rw [hrb, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
            show constantCoeff (place e G) = 1 by
              rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
                hreg, Op.embed_one],
            show constantCoeff (place e B) = 1 by
              rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
                hBreg, Op.embed_one],
            one_mul, mul_one, constantCoeff_C]
          exact (hF b).mono (by omega)
        · -- `b < r` and `p + r ≤ (e 1).val = (e 0).val + 1`, hence `p + b ≤ (e 0).val`!
          have hdisj : ∀ i : Fin 2, p + b ≤ (e i).val := by
            intro i; fin_cases i <;> dsimp <;> omega
          have hzero : coeff (r - b) (place e G * C (coeff b F) * place e B) = 0 := by
            have hmove : coeff (r - b) (place e G * C (coeff b F) * place e B) =
                coeff (r - b) (place e G * place e B * C (coeff b F)) :=
              commute_triple_coeff_eq (place e G) (place e B) (coeff b F) fun j _ => by
                rw [coeff_place]; exact ((hF b).commute_embed e hdisj (coeff j B)).symm
            rw [hmove, ← map_mul, hGB, map_one, one_mul, coeff_C, ite_eq_right hrb]
          rw [hzero]; exact InPrefix.zero
    have hexp : coeff r (place e G * F * place e B) =
        ∑ b ∈ Finset.range (r + 1), coeff (r - b) (place e G * C (coeff b F) * place e B) := by
      simp only [coeff_mul, coeff_C, mul_ite, mul_zero, Finset.sum_mul]
      calc ∑ p ∈ Finset.antidiagonal r,
            ∑ q ∈ Finset.antidiagonal p.1, coeff q.1 (place e G) * coeff q.2 F * coeff p.2 (place e B)
          = ∑ b ∈ Finset.range (r + 1), ∑ q ∈ Finset.antidiagonal (r - b),
              coeff q.1 (place e G) * coeff b F * coeff q.2 (place e B) := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_nbij (fun x => ⟨x.2.2, (x.2.1, x.1.2)⟩) ?_ ?_ ?_ ?_
            · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
              simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx ⊢; omega
            · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx ⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩ hy heq
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
              simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
              obtain ⟨rfl, rfl, rfl⟩ := heq
              have : p1 = p1' := by omega
              subst this; rfl
            · rintro ⟨b, ⟨a, c⟩⟩ hy
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hy
              exact ⟨⟨(a + b, c), (a, b)⟩, by
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
                exact ⟨by omega, trivial⟩, rfl⟩
            · rintro _ _; rfl
        _ = ∑ b ∈ Finset.range (r + 1), ∑ q ∈ Finset.antidiagonal (r - b),
              ∑ s ∈ Finset.antidiagonal q.1,
                if s.2 = 0 then coeff s.1 (place e G) * coeff b F * coeff q.2 (place e B) else 0 := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single (q.1, 0)]
            · simp
            · intro s hs hne
              have := Finset.mem_antidiagonal.mp hs
              simp [show s.2 ≠ 0 from fun h0 => hne (Prod.ext (by omega) h0)]
            · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero q.1)) h
        _ = ∑ b ∈ Finset.range (r + 1), ∑ q ∈ Finset.antidiagonal (r - b),
              ∑ s ∈ Finset.antidiagonal q.1,
                (if s.2 = 0 then coeff s.1 (place e G) * coeff b F else 0) * coeff q.2 (place e B) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun s _ => ?_
            split_ifs <;> simp
    rw [hexp]
    exact InPrefix.sum fun b hb => hterm b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
  · simp [InPrefix, hr_lt]

private theorem PrefixSupported.conj_doubleSweep_at (g z : ℂ) {N : ℕ} (m p k : ℕ)
    (F : OpSeries N) (hF : PrefixSupported p F)
    (e : Fin (m + 1) ↪ Fin N)
    (he : ∀ i : Fin (m + 1), (e i).val = k + i.val) :
    PrefixSupported p (place e (doubleSweep g z m) * F * place e (doubleSweepInv g z m)) := by
  induction m generalizing k F with
  | zero =>
    simpa [doubleSweep_zero, show doubleSweepInv g z 0 = 1 by
      have h := doubleSweep_mul_inv g z 0; rwa [doubleSweep_zero, one_mul] at h] using hF
  | succ m ih =>
    have hcomp_first : place e (first m (checked g z)) =
        place ((XXZAxialField.cutBond (0 : Fin (m + 1))).trans e) (checked g z) := by
      ext r s t; simp [coeff_place, Op.embed_embed]
    have hcomp_first_inv : place e (first m (gateInverse g z)) =
        place ((XXZAxialField.cutBond (0 : Fin (m + 1))).trans e) (gateInverse g z) := by
      ext r s t; simp [coeff_place, Op.embed_embed]
    let e_tail : Fin (m + 1) ↪ Fin N := (Fin.succEmb (m + 1)).trans e
    have he_tail (i : Fin (m + 1)) : (e_tail i).val = (k + 1) + i.val := by
      change (e i.succ).val = _; rw [he]; simp; omega
    have hcomp_tail (H : OpSeries (m + 1)) : place e (tail H) = place e_tail H := by
      ext r s t; simp [coeff_place, Op.embed_embed]; rfl
    let ef := (XXZAxialField.cutBond (0 : Fin (m + 1))).trans e
    have hbond : (ef 1).val = (ef 0).val + 1 := by
      change (e 1).val = (e 0).val + 1
      rw [he, he]; simp
    have hstep :
        place e (doubleSweep g z (m + 1)) * F * place e (doubleSweepInv g z (m + 1)) =
        place ef (checked g z) *
          (place e_tail (doubleSweep g z m) *
            (place ef (checked g z) * F * place ef (gateInverse g z)) *
            place e_tail (doubleSweepInv g z m)) *
          place ef (gateInverse g z) := by
      rw [doubleSweep_succ, doubleSweepInv_succ]
      simp only [map_mul, hcomp_first, hcomp_first_inv, hcomp_tail]
      simp only [mul_assoc, ef]
    rw [hstep]
    have h1 := hF.conj_bond ef (checked g z) (gateInverse g z)
      (checked_mul_inverse g z) (checked_regular g z) (gateInverse_regular g z) hbond
    have h2 : PrefixSupported p (place e_tail (doubleSweep g z m) *
        (place ef (checked g z) * F * place ef (gateInverse g z)) *
        place e_tail (doubleSweepInv g z m)) :=
      ih (k + 1) _ h1 e_tail he_tail
    exact h2.conj_bond ef (checked g z) (gateInverse g z)
      (checked_mul_inverse g z) (checked_regular g z) (gateInverse_regular g z) hbond

private theorem first_prefixSupported_one (g z : ℂ) (n : ℕ) :
    PrefixSupported 1 (first n (checked g z)) := by
  intro r
  cases r with
  | zero =>
    rw [coeff_place, coeff_zero_eq_constantCoeff_apply, checked_regular, Op.embed_one]
    exact InPrefix.one
  | succ r =>
    by_cases h2 : 2 ≤ n + 2
    · have hle : 2 ≤ 1 + (r + 1) := by omega
      have h : InPrefix 2 (coeff (r + 1) (first n (checked g z))) := by
        simp only [InPrefix, h2, ↓reduceDIte]
        refine ⟨coeff (r + 1) (checked g z), ?_⟩
        rw [coeff_place]; congr 1
        apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
      exact h.mono hle
    · simp [InPrefix, show ¬ (1 + (r + 1) ≤ n + 2) by omega]

private theorem borderSeries_prefixSupported (g z : ℂ) (n : ℕ) :
    PrefixSupported 0 (borderSeries g z n) := by
  have h1 : PrefixSupported 1 (first n (checked g z)) := first_prefixSupported_one g z n
  have h2 : PrefixSupported 1 (tail (doubleSweep g z n) * first n (checked g z) *
      tail (doubleSweepInv g z n)) := by
    have h := PrefixSupported.conj_doubleSweep_at g z n 1 1 (first n (checked g z)) h1
      (Fin.succEmb (n + 1)) (fun i => by simp; omega)
    simpa [tail] using h
  have h3 : PrefixSupported 1 (first n (checked g z) *
      (tail (doubleSweep g z n) * first n (checked g z) * tail (doubleSweepInv g z n))) := by
    intro r
    rw [coeff_mul]
    refine InPrefix.sum fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    cases hp1 : p.1 with
    | zero =>
      rw [coeff_place, coeff_zero_eq_constantCoeff_apply, checked_regular, Op.embed_one, one_mul]
      exact (h2 p.2).mono (by omega)
    | succ a =>
      have hf : InPrefix 2 (coeff (a + 1) (first n (checked g z))) := by
        have h2le : 2 ≤ n + 2 := by omega
        simp only [InPrefix, h2le, ↓reduceDIte]
        refine ⟨coeff (a + 1) (checked g z), ?_⟩
        rw [coeff_place]; congr 1
        apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
      exact (hf.mono (by omega)).mul ((h2 p.2).mono (by omega))
  intro r
  simp only [zero_add]
  by_cases hr : r ≤ n + 1
  · have hr' : 1 + r ≤ n + 2 := by omega
    have h := h3 r
    simp only [InPrefix, hr', ↓reduceDIte] at h
    obtain ⟨B, hB⟩ := h
    simp only [InPrefix, hr, ↓reduceDIte]
    refine ⟨Matrix.of fun s' t' => ∑ a : Spin,
        B (fun i => Fin.cons (α := fun _ => Spin) a s' (i.cast (Nat.add_comm 1 r)))
          (fun i => Fin.cons (α := fun _ => Spin) a t' (i.cast (Nat.add_comm 1 r))), ?_⟩
    ext s t
    rw [borderSeries, show first n (checked g z) * tail (doubleSweep g z n) *
        first n (checked g z) * tail (doubleSweepInv g z n) =
        first n (checked g z) * (tail (doubleSweep g z n) * first n (checked g z) *
          tail (doubleSweepInv g z n)) by simp only [mul_assoc], coeff_tr0, hB]
    conv_rhs => rw [Op.embed_apply, Matrix.of_apply]
    simp only [Op.embed_apply]
    by_cases hc : ∀ i : Fin (n + 1), (∀ m : Fin r, prefixEmb hr m ≠ i) → s i = t i
    · rw [ite_eq_left hc]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ite_eq_left (by
        intro i hi
        cases i using Fin.cases with
        | zero => exact absurd rfl (hi ⟨0, by omega⟩)
        | succ j =>
          apply hc j
          intro m hm
          have hmv : m.val = j.val := congrArg Fin.val hm
          exact hi ⟨j.val + 1, by have := m.isLt; omega⟩ (Fin.ext rfl))]
      congr 1 <;> (
        funext i
        rcases Fin.eq_zero_or_eq_succ (i.cast (Nat.add_comm 1 r)) with hi | ⟨j, hj⟩
        · rw [hi, Fin.cons_zero]
          have h0 : prefixEmb hr' i = 0 :=
            Fin.ext (show (prefixEmb hr' i).val = 0 from congrArg Fin.val hi)
          exact (congrArg (Fin.cons a _) h0).trans (Fin.cons_zero _ _)
        · rw [hj, Fin.cons_succ]
          have hs : prefixEmb hr' i = (prefixEmb hr j).succ :=
            Fin.ext (show (prefixEmb hr' i).val = (prefixEmb hr j).val + 1 from congrArg Fin.val hj)
          exact (congrArg (Fin.cons a _) hs).trans (Fin.cons_succ _ _ _))
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ite_eq_right (by
        intro h
        exact hc fun j hj => h j.succ (fun m hm => by
          have hmv : m.val = j.val + 1 := congrArg Fin.val hm
          exact hj ⟨j.val, by have := m.isLt; omega⟩ (Fin.ext rfl)))]
  · simp [InPrefix, hr]

private theorem borderInv_prefixSupported (g z : ℂ) (n : ℕ) :
    PrefixSupported 0 (borderInv g z n) := by
  intro r
  simp only [zero_add]
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have heq := congrArg (coeff r) (border_mul_inv g z n)
    rw [coeff_mul, coeff_one] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, r)).mpr (zero_add r))] at heq
    rw [coeff_zero_eq_constantCoeff_apply, borderSeries_regular, smul_mul_assoc, one_mul] at heq
    have hrest : InPrefix r (∑ p ∈ (Finset.antidiagonal r).erase (0, r),
        coeff p.1 (borderSeries g z n) * coeff p.2 (borderInv g z n)) := by
      refine InPrefix.sum fun p hp => ?_
      have hne : p ≠ (0, r) := (Finset.mem_erase.mp hp).1
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hlt : p.2 < r := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      exact ((borderSeries_prefixSupported g z n p.1).mono (by omega)).mul
        ((ih p.2 hlt).mono (by omega))
    have hgoal : coeff r (borderInv g z n) =
        (1 / 2 : ℂ) • ((if r = 0 then (1 : Op Spin (Fin (n + 1))) else 0) -
          ∑ p ∈ (Finset.antidiagonal r).erase (0, r),
            coeff p.1 (borderSeries g z n) * coeff p.2 (borderInv g z n)) := by
      have h2 := eq_sub_of_add_eq heq
      rw [← h2, smul_smul]; norm_num
    rw [hgoal]
    refine InPrefix.smul _ (InPrefix.sub ?_ hrest)
    split_ifs
    · exact InPrefix.one
    · exact InPrefix.zero

/-! ### Border peeling and left bulk peeling -/

private theorem triple_coeff_expand {N : ℕ} (A B C' : OpSeries N) (k : ℕ) :
    coeff k (A * B * C') =
      ∑ d ∈ Finset.range (k + 1), coeff (k - d) (A * C (coeff d B) * C') := by
  simp only [coeff_mul, coeff_C, mul_ite, mul_zero, Finset.sum_mul]
  calc ∑ p ∈ Finset.antidiagonal k,
        ∑ q ∈ Finset.antidiagonal p.1, coeff q.1 A * coeff q.2 B * coeff p.2 C'
      = ∑ d ∈ Finset.range (k + 1), ∑ q ∈ Finset.antidiagonal (k - d),
          coeff q.1 A * coeff d B * coeff q.2 C' := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij (fun x => ⟨x.2.2, (x.2.1, x.1.2)⟩) ?_ ?_ ?_ ?_
        · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx ⊢; omega
        · rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ hx ⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩ hy heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
          simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          have : p1 = p1' := by omega
          subst this; rfl
        · rintro ⟨d, ⟨a, c⟩⟩ hy
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hy
          exact ⟨⟨(a + d, c), (a, d)⟩, by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
            exact ⟨by omega, trivial⟩, rfl⟩
        · rintro _ _; rfl
    _ = ∑ d ∈ Finset.range (k + 1), ∑ q ∈ Finset.antidiagonal (k - d),
          ∑ s ∈ Finset.antidiagonal q.1,
            if s.2 = 0 then coeff s.1 A * coeff d B * coeff q.2 C' else 0 := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (q.1, 0)]
        · simp
        · intro s hs hne
          have := Finset.mem_antidiagonal.mp hs
          simp [show s.2 ≠ 0 from fun h0 => hne (Prod.ext (by omega) h0)]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero q.1)) h
    _ = ∑ d ∈ Finset.range (k + 1), ∑ q ∈ Finset.antidiagonal (k - d),
          ∑ s ∈ Finset.antidiagonal q.1,
            (if s.2 = 0 then coeff s.1 A * coeff d B else 0) * coeff q.2 C' := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp

/-- If `E` and `Einv` are inverse `PrefixSupported q` series with `E[0] = c • 1`, `Einv[0] = c⁻¹ • 1`,
and `L[d]` has open-chain range `≤ d + 2`, then conjugating `L` by `E` leaves every Pauli
coefficient touching `Fin.last (N - 1)` unchanged whenever `q + k + 1 ≤ N - 1`. -/
private theorem coeff_conj_prefix_eq {N q k : ℕ}
    (E Einv L : OpSeries N) (hEE : E * Einv = 1)
    (hE : PrefixSupported q E) (hEinv : PrefixSupported q Einv)
    (_hE0 : constantCoeff E * constantCoeff Einv = 1)
    (hE0_comm : ∀ X : Op Spin (Fin N), constantCoeff E * X * constantCoeff Einv = X)
    (hL : ∀ d ≤ k, coeff d L ∈ Chain.rangeLE Spin .openFree N (d + 2))
    (hroom : q + k + 1 < N)
    (w : PauliWord N) (hlast : w ⟨N - 1, by omega⟩ ≠ .I) :
    w.coeff (coeff k (E * L * Einv)) = w.coeff (coeff k L) := by
  have hterm (d : ℕ) (hd : d ≤ k) (A : Op Spin (Fin N))
      (hA : A ∈ Chain.rangeLE Spin .openFree N (d + 2)) :
      w.coeff (coeff (k - d) (E * C A * Einv)) =
        if d = k then w.coeff A else 0 := by
    induction hA using Submodule.span_induction with
    | zero => simp
    | add X Y _ _ hX hY =>
      rw [map_add, mul_add, add_mul, map_add, PauliWord.coeff_add, hX, hY, PauliWord.coeff_add]
      split_ifs <;> simp
    | smul c X _ hX =>
      rw [C_smul_op, mul_smul_comm, smul_mul_assoc, coeff_smul_op, PauliWord.coeff_smul, hX,
        PauliWord.coeff_smul]
      split_ifs <;> simp
    | mem X hX =>
      by_cases hdk : d = k
      · subst hdk
        simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_C,
          hE0_comm, ↓reduceIte]
      · simp only [hdk, ↓reduceIte]
        have hkd_ne : k - d ≠ 0 := by omega
        rcases hX with rfl | ⟨m, hmN, hmd, j, hj, B, rfl⟩
        · rw [map_one, mul_one, hEE, coeff_one, ite_eq_right hkd_ne, PauliWord.coeff_zero]
        · simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hfar : q + (k - d) ≤ j.val
          · have hzero : coeff (k - d) (E * C (Op.embed (Chain.shift j hmN) B) * Einv) = 0 := by
              have hmove : coeff (k - d) (E * C (Op.embed (Chain.shift j hmN) B) * Einv) =
                  coeff (k - d) (E * Einv * C (Op.embed (Chain.shift j hmN) B)) :=
                commute_triple_coeff_eq E Einv _ fun r hr => by
                  have hge : ∀ i : Fin m, q + r ≤ (Chain.shift j hmN i).val := by
                    intro i
                    change q + r ≤ (j.val + i.val) % N
                    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
                    omega
                  exact (hEinv r).commute_embed (Chain.shift j hmN) hge B
              rw [hmove, hEE, one_mul, coeff_C, ite_eq_right hkd_ne]
            rw [hzero, PauliWord.coeff_zero]
          · -- `j.val < q + (k - d)`, so `j.val + m ≤ q + k + 1 ≤ N - 1`, misses site `N - 1`!
            have hpre : InPrefix (N - 1) (coeff (k - d) (E * C (Op.embed (Chain.shift j hmN) B) * Einv)) := by
              rw [coeff_mul]
              refine InPrefix.sum fun p hp => ?_
              have hp_sum := Finset.mem_antidiagonal.mp hp
              rw [coeff_mul]
              simp only [Finset.sum_mul]
              refine InPrefix.sum fun s hs => ?_
              have hs_sum := Finset.mem_antidiagonal.mp hs
              by_cases hs2 : s.2 = 0
              · rw [hs2, coeff_C, ite_eq_left rfl]
                have hA_pre : InPrefix (N - 1) (Op.embed (Chain.shift j hmN) B) := by
                  have hle : N - 1 ≤ N := by omega
                  simp only [InPrefix, hle, ↓reduceDIte]
                  let e' : Fin m ↪ Fin (N - 1) :=
                    { toFun := fun i => ⟨j.val + i.val, by have := i.isLt; omega⟩
                      inj' := fun a b eq => Fin.ext (by
                        have := congrArg Fin.val eq; dsimp at this; omega) }
                  refine ⟨Op.embed e' B, ?_⟩
                  rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i
                  apply Fin.ext
                  change (j.val + i.val) % N = j.val + i.val
                  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
                exact (((hE s.1).mono (by omega)).mul hA_pre).mul ((hEinv p.2).mono (by omega))
              · simp only [coeff_C, hs2, ↓reduceIte, mul_zero, zero_mul]; exact InPrefix.zero
            exact hpre.coeff_eq_zero w (i := ⟨N - 1, by omega⟩) le_rfl hlast
  rw [triple_coeff_expand, pauliCoeff_sum]
  have heq (d : ℕ) (hd : d ∈ Finset.range (k + 1)) :
      w.coeff (coeff (k - d) (E * C (coeff d L) * Einv)) =
        if d = k then w.coeff (coeff k L) else 0 := by
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have := hterm d hdk (coeff d L) (hL d hdk)
    by_cases h : d = k
    · subst h; simpa using this
    · simpa [h] using this
  rw [Finset.sum_congr rfl heq]
  simp [Finset.mem_range]

/-- Peeling off the left auxiliary boundary `borderSeries`: for `k + 2 ≤ n + 1` and any
Pauli word acting nontrivially on the rightmost site `Fin.last n`, `openCharge` and
`sweepLog` have the exact same coefficient. -/
theorem coeff_openCharge_eq_sweepLog (g z : ℂ) {n k : ℕ} (hroom : k + 1 < n + 1)
    (w : PauliWord (n + 1)) (hlast : w (Fin.last n) ≠ .I) :
    w.coeff (openCharge g z (n + 1) k) = w.coeff (coeff k (sweepLog g z n)) := by
  have hroom' : 0 + k + 1 < n + 1 := by omega
  rw [openCharge, openLogSeries_eq_border_add_sweep, map_add, PauliWord.coeff_add]
  have hborder : w.coeff (coeff k (physicalDerivative (borderSeries g z n) * borderInv g z n)) = 0 := by
    have hpre : InPrefix (k + 1) (coeff k (physicalDerivative (borderSeries g z n) * borderInv g z n)) := by
      rw [coeff_mul]
      refine InPrefix.sum fun p hp => ?_
      have := Finset.mem_antidiagonal.mp hp
      rw [coeff_physicalDerivative]
      exact (((borderSeries_prefixSupported g z n (p.1 + 1)).nsmul _).mono (by omega)).mul
        ((borderInv_prefixSupported g z n p.2).mono (by omega))
    exact hpre.coeff_eq_zero w (i := Fin.last n) (by simp; omega) hlast
  rw [hborder, zero_add]
  have h0_inv : constantCoeff (borderInv g z n) = (1 / 2 : ℂ) • (1 : Op Spin (Fin (n + 1))) := by
    simp [borderInv, twoUnit]
  refine coeff_conj_prefix_eq (borderSeries g z n) (borderInv g z n) (sweepLog g z n)
    (border_mul_inv g z n) (borderSeries_prefixSupported g z n) (borderInv_prefixSupported g z n)
    (by rw [borderSeries_regular, h0_inv, smul_mul_smul_comm, mul_one]; norm_num)
    (fun X => by rw [borderSeries_regular, h0_inv, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      smul_smul]; norm_num)
    (fun d _ => sweepLog_mem_rangeLE g z n d) hroom' w hlast

/-- Exact three-term logarithmic-derivative recursion for `sweepLog`. -/
private theorem sweepLog_succ (g z : ℂ) (m : ℕ) :
    let D := physicalDerivative (checked g z) * gateInverse g z
    sweepLog g z (m + 1) =
      first m D +
      first m (checked g z) * tail (sweepLog g z m) * first m (gateInverse g z) +
      first m (checked g z) *
        (tail (doubleSweep g z m) * first m D * tail (doubleSweepInv g z m)) *
        first m (gateInverse g z) := by
  intro D
  rw [sweepLog, doubleSweep_succ, doubleSweepInv_succ, physicalDerivative_mul,
    physicalDerivative_mul, add_mul, add_mul]
  have hD : first m (physicalDerivative (checked g z)) * first m (gateInverse g z) = first m D :=
    (map_mul (first m) _ _).symm
  have hd_first : physicalDerivative (first m (checked g z)) =
      first m (physicalDerivative (checked g z)) :=
    physicalDerivative_place _ _
  have hd_tail : physicalDerivative (tail (doubleSweep g z m)) =
      tail (physicalDerivative (doubleSweep g z m)) :=
    physicalDerivative_place _ _
  rw [hd_first, hd_tail]
  have ht1 : first m (physicalDerivative (checked g z)) * tail (doubleSweep g z m) *
        first m (checked g z) *
        (first m (gateInverse g z) * tail (doubleSweepInv g z m) * first m (gateInverse g z)) =
      first m D := by
    calc _ = first m (physicalDerivative (checked g z)) * tail (doubleSweep g z m) *
              (first m (checked g z) * first m (gateInverse g z)) *
              tail (doubleSweepInv g z m) * first m (gateInverse g z) := by simp only [mul_assoc]
      _ = first m (physicalDerivative (checked g z)) *
              (tail (doubleSweep g z m) * tail (doubleSweepInv g z m)) *
              first m (gateInverse g z) := by
            rw [← map_mul, checked_mul_inverse, map_one, mul_one]; simp only [mul_assoc]
      _ = first m D := by
            rw [← map_mul, doubleSweep_mul_inv, map_one, mul_one, hD]
  have ht2 : first m (checked g z) * tail (physicalDerivative (doubleSweep g z m)) *
        first m (checked g z) *
        (first m (gateInverse g z) * tail (doubleSweepInv g z m) * first m (gateInverse g z)) =
      first m (checked g z) * tail (sweepLog g z m) * first m (gateInverse g z) := by
    calc _ = first m (checked g z) * tail (physicalDerivative (doubleSweep g z m)) *
              (first m (checked g z) * first m (gateInverse g z)) *
              tail (doubleSweepInv g z m) * first m (gateInverse g z) := by simp only [mul_assoc]
      _ = first m (checked g z) *
              (tail (physicalDerivative (doubleSweep g z m)) * tail (doubleSweepInv g z m)) *
              first m (gateInverse g z) := by
            rw [← map_mul, checked_mul_inverse, map_one, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [← map_mul]; rfl
  have ht3 : first m (checked g z) * tail (doubleSweep g z m) *
        first m (physicalDerivative (checked g z)) *
        (first m (gateInverse g z) * tail (doubleSweepInv g z m) * first m (gateInverse g z)) =
      first m (checked g z) *
        (tail (doubleSweep g z m) * first m D * tail (doubleSweepInv g z m)) *
        first m (gateInverse g z) := by
    simp only [mul_assoc]
    rw [← mul_assoc (first m (physicalDerivative (checked g z))) (first m (gateInverse g z)), hD]
  rw [add_mul, ht1, ht2, ht3]

private theorem first_const_inPrefix2 {m : ℕ} (F : OpSeries 2) (r : ℕ) :
    InPrefix 2 (coeff r (first m F)) := by
  have h2 : 2 ≤ m + 2 := by omega
  simp only [InPrefix, h2, ↓reduceDIte]
  refine ⟨coeff r F, ?_⟩
  rw [coeff_place]; congr 1
  apply Function.Embedding.ext; intro i; fin_cases i <;> rfl

/-- Left peeling for `sweepLog`: for `m ≥ k + 1` and any word with `w 0 = I` and
`w (Fin.last (m + 1)) ≠ I`, the coefficient in `sweepLog (m + 1)` equals the coefficient
of `Fin.tail w` in `sweepLog m`. -/
private theorem coeff_sweepLog_step (g z : ℂ) {m k : ℕ} (hroom : k + 1 ≤ m)
    (v : PauliWord (m + 1)) (hlast : v (Fin.last m) ≠ .I) :
    PauliWord.coeff (Fin.cons .I v : PauliWord (m + 2)) (coeff k (sweepLog g z (m + 1))) =
      v.coeff (coeff k (sweepLog g z m)) := by
  let w : PauliWord (m + 2) := Fin.cons .I v
  have hwlast : w (Fin.last (m + 1)) ≠ .I := hlast
  let D := physicalDerivative (checked g z) * gateInverse g z
  rw [sweepLog_succ, map_add, map_add, PauliWord.coeff_add, PauliWord.coeff_add]
  have h1 : w.coeff (coeff k (first m D)) = 0 :=
    (first_const_inPrefix2 D k).coeff_eq_zero w (i := Fin.last (m + 1)) (by simp; omega) hwlast
  have h3 : w.coeff (coeff k (first m (checked g z) *
      (tail (doubleSweep g z m) * first m D * tail (doubleSweepInv g z m)) *
      first m (gateInverse g z))) = 0 := by
    have hD_pre : PrefixSupported 2 (first m D) :=
      fun r => (first_const_inPrefix2 D r).mono (by omega)
    have hconj := PrefixSupported.conj_doubleSweep_at g z m 2 1 (first m D) hD_pre
      (Fin.succEmb (m + 1)) (fun i => by simp; omega)
    have hbond : (XXZAxialField.cutBond (0 : Fin (m + 1)) 1).val =
        (XXZAxialField.cutBond (0 : Fin (m + 1)) 0).val + 1 := by simp [XXZAxialField.cutBond]
    have hfinal := hconj.conj_bond (XXZAxialField.cutBond (0 : Fin (m + 1)))
      (checked g z) (gateInverse g z) (checked_mul_inverse g z) (checked_regular g z)
      (gateInverse_regular g z) hbond
    exact (hfinal k).coeff_eq_zero w (i := Fin.last (m + 1)) (by simp; omega) hwlast
  rw [h1, h3, zero_add, add_zero]
  -- Term 2: `first m G * tail (sweepLog m) * first m B`
  have h2 : w.coeff (coeff k (first m (checked g z) * tail (sweepLog g z m) *
      first m (gateInverse g z))) = w.coeff (coeff k (tail (sweepLog g z m))) := by
    have hf_pre : PrefixSupported 2 (first m (checked g z)) :=
      fun r => (first_const_inPrefix2 _ r).mono (by omega)
    have hb_pre : PrefixSupported 2 (first m (gateInverse g z)) :=
      fun r => (first_const_inPrefix2 _ r).mono (by omega)
    have hterm (d : ℕ) (hd : d ≤ k) (A : Op Spin (Fin (m + 1)))
        (hA : A ∈ Chain.rangeLE Spin .openFree (m + 1) (d + 2)) :
        w.coeff (coeff (k - d) (first m (checked g z) *
          C (Op.embed (Fin.succEmb (m + 1)) A) * first m (gateInverse g z))) =
          if d = k then w.coeff (Op.embed (Fin.succEmb (m + 1)) A) else 0 := by
      have hf0 : constantCoeff (first m (checked g z)) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
          checked_regular, Op.embed_one]
      have hb0 : constantCoeff (first m (gateInverse g z)) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
          gateInverse_regular, Op.embed_one]
      by_cases hdk : d = k
      · subst hdk
        simp [coeff_zero_eq_constantCoeff_apply, hf0, hb0]
      · simp only [hdk, ↓reduceIte]
        have hkd_ne : k - d ≠ 0 := by omega
        induction hA using Submodule.span_induction with
        | zero => simp [Op.embed_zero]
        | add X Y _ _ hX hY =>
          rw [Op.embed_add, map_add, mul_add, add_mul, map_add, PauliWord.coeff_add, hX, hY, add_zero]
        | smul c X _ hX =>
          rw [Op.embed_smul, C_smul_op, mul_smul_comm, smul_mul_assoc, coeff_smul_op,
            PauliWord.coeff_smul, hX, mul_zero]
        | mem X hX =>
          rcases hX with rfl | ⟨l, hlN, hld, j, hj, B, rfl⟩
          · rw [Op.embed_one, map_one, mul_one, ← map_mul, checked_mul_inverse, map_one,
              coeff_one, ite_eq_right hkd_ne, PauliWord.coeff_zero]
          · simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_cases hj0 : j.val = 0
            · -- touches site 1: lies in `[1, d + 2] ⊆ [0, k + 1]` since `d < k ≤ m - 1`!
              have hpre : InPrefix (m + 1) (coeff (k - d) (first m (checked g z) *
                  C (Op.embed (Fin.succEmb (m + 1)) (Op.embed (Chain.shift j hlN) B)) *
                  first m (gateInverse g z))) := by
                have hA_pre : InPrefix (m + 1)
                    (Op.embed (Fin.succEmb (m + 1)) (Op.embed (Chain.shift j hlN) B)) := by
                  rw [Op.embed_embed]
                  have hle : m + 1 ≤ m + 2 := by omega
                  simp only [InPrefix, hle, ↓reduceDIte]
                  let e' : Fin l ↪ Fin (m + 1) :=
                    { toFun := fun i => ⟨1 + i.val, by have := i.isLt; omega⟩
                      inj' := fun a b eq => Fin.ext (by
                        have := congrArg Fin.val eq; dsimp at this; omega) }
                  refine ⟨Op.embed e' B, ?_⟩
                  rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i
                  apply Fin.ext
                  change (j.val + i.val) % (m + 1) + 1 = 1 + i.val
                  rw [hj0, zero_add, Nat.mod_eq_of_lt (by have := i.isLt; omega), add_comm]
                rw [coeff_mul]
                refine InPrefix.sum fun p _ => ?_
                rw [coeff_mul]; simp only [Finset.sum_mul]
                refine InPrefix.sum fun s _ => ?_
                by_cases hs2 : s.2 = 0
                · rw [hs2, coeff_C, ite_eq_left rfl]
                  exact (((first_const_inPrefix2 _ s.1).mono (by omega)).mul hA_pre).mul
                    ((first_const_inPrefix2 _ p.2).mono (by omega))
                · simp only [coeff_C, hs2, ↓reduceIte, mul_zero, zero_mul]; exact InPrefix.zero
              exact hpre.coeff_eq_zero w (i := Fin.last (m + 1)) (by simp) hwlast
            · -- `j.val ≥ 1`: embedded sites are `≥ 2`, disjoint from `{0, 1}`!
              have hdisj : ∀ a : Fin 2, ∀ b : Fin l,
                  XXZAxialField.cutBond (0 : Fin (m + 1)) a ≠
                    (Fin.succEmb (m + 1)) (Chain.shift j hlN b) := by
                intro a b eq
                have hlt : j.val + b.val < m + 1 := by have := b.isLt; omega
                have hv : (XXZAxialField.cutBond (0 : Fin (m + 1)) a).val =
                    (j.val + b.val) % (m + 1) + 1 := congrArg Fin.val eq
                rw [Nat.mod_eq_of_lt hlt] at hv
                fin_cases a
                · change 0 = j.val + b.val + 1 at hv; omega
                · change 1 = j.val + b.val + 1 at hv; omega
              have hzero : coeff (k - d) (first m (checked g z) *
                  C (Op.embed (Fin.succEmb (m + 1)) (Op.embed (Chain.shift j hlN) B)) *
                  first m (gateInverse g z)) = 0 := by
                have hcomm (Y : Op Spin (Fin 2)) :
                    Commute (Op.embed (XXZAxialField.cutBond (0 : Fin (m + 1))) Y)
                      (Op.embed (Fin.succEmb (m + 1)) (Op.embed (Chain.shift j hlN) B)) := by
                  rw [Op.embed_embed]
                  exact XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _ hdisj _ _
                have hmove : coeff (k - d) (first m (checked g z) *
                    C (Op.embed (Fin.succEmb (m + 1)) (Op.embed (Chain.shift j hlN) B)) *
                    first m (gateInverse g z)) =
                    coeff (k - d) (first m (checked g z) * first m (gateInverse g z) *
                      C (Op.embed (Fin.succEmb (m + 1)) (Op.embed (Chain.shift j hlN) B))) :=
                  commute_triple_coeff_eq _ _ _ fun r _ => by
                    rw [coeff_place]; exact hcomm _
                rw [hmove, ← map_mul, checked_mul_inverse, map_one, one_mul, coeff_C, ite_eq_right hkd_ne]
              rw [hzero, PauliWord.coeff_zero]
    rw [triple_coeff_expand, pauliCoeff_sum]
    have heq (d : ℕ) (hd : d ∈ Finset.range (k + 1)) :
        w.coeff (coeff (k - d) (first m (checked g z) * C (coeff d (tail (sweepLog g z m))) *
          first m (gateInverse g z))) =
          if d = k then w.coeff (coeff k (tail (sweepLog g z m))) else 0 := by
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [coeff_place]
      have := hterm d hdk (coeff d (sweepLog g z m)) (sweepLog_mem_rangeLE g z m d)
      by_cases h : d = k
      · subst h; simpa [coeff_place] using this
      · simpa [h] using this
    rw [Finset.sum_congr rfl heq]
    simp [Finset.mem_range]
  rw [h2, coeff_place, coeff_tail_word]
  simp

/-- Right-aligned placement of a Pauli word of length `m` inside `Fin N`. -/
def placeWordRight {m N : ℕ} (hle : m ≤ N) (w : PauliWord m) : PauliWord N :=
  fun i => if h : N - m ≤ i.val then w ⟨i.val - (N - m), by have := i.isLt; omega⟩ else .I

private theorem coeff_sweepLog_eq_base (g z : ℂ) (k : ℕ) {n : ℕ} (hroom : k + 1 ≤ n)
    (w : PauliWord (k + 2)) (hlast : w (Fin.last (k + 1)) ≠ .I) :
    (placeWordRight (by omega : k + 2 ≤ n + 1) w).coeff (coeff k (sweepLog g z n)) =
      w.coeff (coeff k (sweepLog g z (k + 1))) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases (show k + 1 = m + 1 ∨ k + 1 ≤ m by omega) with heq | hlt
    · have hm : m = k := by omega
      subst m
      have hsame : placeWordRight (le_refl (k + 2)) w = w := by
        funext i; simp [placeWordRight]
      rw [hsame]
    · have hw_cons : placeWordRight (by omega : k + 2 ≤ m + 2) w =
          Fin.cons .I (placeWordRight (by omega : k + 2 ≤ m + 1) w) := by
        funext i
        cases i using Fin.cases with
        | zero =>
          rw [placeWordRight, dite_eq_right (by dsimp; omega)]; rfl
        | succ j =>
          simp only [placeWordRight, Fin.val_succ, Fin.cons_succ]
          by_cases h : m + 1 - (k + 2) ≤ j.val
          · rw [dite_eq_left (by omega), dite_eq_left h]
            congr 1; apply Fin.ext; dsimp; omega
          · rw [dite_eq_right (by omega), dite_eq_right h]
      have hrlast : placeWordRight (by omega : k + 2 ≤ m + 1) w (Fin.last m) ≠ .I := by
        simp only [placeWordRight, Fin.val_last]
        rw [dite_eq_left (by omega)]
        have : (⟨m - (m + 1 - (k + 2)), by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
          apply Fin.ext; dsimp; omega
        rw [this]; exact hlast
      rw [hw_cons, coeff_sweepLog_step g z hlt _ hrlast, ih hlt]

/-! ### Exact Jacobi cancellation and top-order full-span theorem -/

private def opLie {N : ℕ} (A B : Op Spin (Fin N)) : Op Spin (Fin N) := A * B - B * A

private def lastBondEmb (n : ℕ) : Fin 2 ↪ Fin (n + 2) where
  toFun i := ⟨n + i.val, by have := i.isLt; omega⟩
  inj' a b eq := Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega)

private def leftNest (h : Op Spin (Fin 2)) : (n : ℕ) → Op Spin (Fin (n + 2))
  | 0 => h
  | n + 1 => opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
      (Op.embed (Fin.succEmb (n + 2)) (leftNest h n))

private def rightNest (h : Op Spin (Fin 2)) : (n : ℕ) → Op Spin (Fin (n + 2))
  | 0 => h
  | n + 1 => opLie (Op.embed (lastBondEmb (n + 1)) h)
      (Op.embed (Fin.castSuccEmb (n := n + 2)) (rightNest h n))

private theorem opLie_jacobi_disjoint {N : ℕ} (A B C : Op Spin (Fin N)) (hAB : Commute A B) :
    opLie A (opLie B C) = opLie B (opLie A C) := by
  have h : A * B = B * A := hAB.eq
  simp only [opLie, mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc A B, h, mul_assoc B A]
  abel

/-- Exact Jacobi relation for nearest-neighbor bond commutators:
`[h_0, [h_1, ..., h_n]] = (-1)^n [h_n, ..., [h_1, h_0]]`. -/
private theorem leftNest_eq_rightNest (h : Op Spin (Fin 2)) (n : ℕ) :
    leftNest h n = ((-1 : ℂ) ^ n) • rightNest h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [leftNest, rightNest]
    | 1 =>
      simp only [leftNest, rightNest, pow_one, neg_one_smul, opLie]
      have h0 : Op.embed (XXZAxialField.cutBond (0 : Fin 2)) h =
          Op.embed (lastBondEmb 1) h → True := fun _ => trivial
      have he0 : XXZAxialField.cutBond (0 : Fin 2) = Fin.castSuccEmb (n := 2) := by
        apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
      have he1 : Fin.succEmb 2 = lastBondEmb 1 := by
        apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
      rw [he0, he1]
      abel
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      change opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 3))) h)
          (Op.embed (Fin.succEmb (n + 3)) (leftNest h (n + 1))) = _
      rw [ih1, Op.embed_smul]
      have hsmul_r {M : ℕ} (c : ℂ) (A B : Op Spin (Fin M)) : opLie A (c • B) = c • opLie A B := by
        simp only [opLie, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [hsmul_r]
      have htail_r : Op.embed (Fin.succEmb (n + 3)) (rightNest h (n + 1)) =
          opLie (Op.embed (lastBondEmb (n + 2)) h)
            (Op.embed (Fin.castSuccEmb (n := n + 3)) (Op.embed (Fin.succEmb (n + 2)) (rightNest h n))) := by
        change Op.embed (Fin.succEmb (n + 3))
          (opLie (Op.embed (lastBondEmb (n + 1)) h)
            (Op.embed (Fin.castSuccEmb (n := n + 2)) (rightNest h n))) = _
        simp only [opLie, Op.embed_sub, Op.embed_mul, Op.embed_embed]
        congr 1 <;> congr 1
        · congr 1; apply Function.Embedding.ext; intro i; apply Fin.ext
          change (n + 1 + i.val) + 1 = n + 2 + i.val; omega
        · congr 1; apply Function.Embedding.ext; intro i; apply Fin.ext
          change (n + 1 + i.val) + 1 = n + 2 + i.val; omega
      rw [htail_r]
      have hdisj : Commute (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 3))) h)
          (Op.embed (lastBondEmb (n + 2)) h) :=
        XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _
          (fun a b eq => by
            have hv : (XXZAxialField.cutBond (0 : Fin (n + 3)) a).val = n + 2 + b.val :=
              congrArg Fin.val eq
            fin_cases a
            · change 0 = n + 2 + b.val at hv; omega
            · change 1 = n + 2 + b.val at hv; omega) _ _
      rw [opLie_jacobi_disjoint _ _ _ hdisj]
      have hinner : opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 3))) h)
            (Op.embed (Fin.castSuccEmb (n := n + 3)) (Op.embed (Fin.succEmb (n + 2)) (rightNest h n))) =
          ((-1 : ℂ) ^ n) • Op.embed (Fin.castSuccEmb (n := n + 3)) (leftNest h (n + 1)) := by
        have hlift : Op.embed (XXZAxialField.cutBond (0 : Fin (n + 3))) h =
            Op.embed (Fin.castSuccEmb (n := n + 3)) (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h) := by
          rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
        rw [hlift, show Op.embed (Fin.castSuccEmb (n := n + 3)) (leftNest h (n + 1)) =
            opLie (Op.embed (Fin.castSuccEmb (n := n + 3)) (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h))
              (Op.embed (Fin.castSuccEmb (n := n + 3)) (Op.embed (Fin.succEmb (n + 2)) (leftNest h n))) by
              simp [leftNest, opLie, Op.embed_sub, Op.embed_mul]]
        rw [ih0, Op.embed_smul, Op.embed_smul, hsmul_r, smul_smul, ← pow_add,
          show n + n = 2 * n by omega, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
      rw [hinner, hsmul_r, ih1, Op.embed_smul, hsmul_r, smul_smul, smul_smul]
      congr 1
      change (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ (n + 2)
      rw [← pow_add, ← pow_add]
      have : n + 1 + n + (n + 1) = n + 2 + 2 * n := by omega
      rw [this, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]

private def bondEmb {N : ℕ} (b : ℕ) (hb : b + 1 < N) : Fin 2 ↪ Fin N where
  toFun i := ⟨b + i.val, by have := i.isLt; omega⟩
  inj' a b' eq := Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega)

private def nestAt {N : ℕ} (h : Op Spin (Fin 2)) (b : ℕ) : (m : ℕ) → (b + m < N) →
    Op Spin (Fin N) → Op Spin (Fin N)
  | 0, _, A => A
  | m + 1, hlt, A =>
    opLie (Op.embed (bondEmb (b + m) (by omega)) h) (nestAt h b m (by omega) A)

private theorem nestAt_succ_start {N : ℕ} (h : Op Spin (Fin 2)) (b m : ℕ)
    (hlt : b + (m + 1) < N) (A : Op Spin (Fin N)) :
    nestAt h b (m + 1) hlt A =
      nestAt h (b + 1) m (by omega) (opLie (Op.embed (bondEmb b (by omega)) h) A) := by
  induction m with
  | zero => simp [nestAt]
  | succ m ih =>
    change opLie (Op.embed (bondEmb (b + (m + 1)) hlt) h)
        (nestAt h b (m + 1) (by omega) A) = _
    rw [ih (by omega)]
    change opLie (Op.embed (bondEmb (b + (m + 1)) hlt) h) _ =
        opLie (Op.embed (bondEmb (b + 1 + m) (by omega)) h) _
    have heq : bondEmb (b + (m + 1)) hlt = bondEmb (b + 1 + m) (by omega) := by
      apply Function.Embedding.ext; intro i; apply Fin.ext
      change b + (m + 1) + i.val = b + 1 + m + i.val; omega
    rw [heq]

private theorem nestAt_eq_rightNest (h : Op Spin (Fin 2)) (n : ℕ) :
    nestAt h 1 n (by omega) (Op.embed (bondEmb 0 (by omega)) h) = rightNest h n := by
  induction n with
  | zero =>
    simp only [nestAt, rightNest]
    ext s t; simp [Op.embed_apply, bondEmb]; rfl
  | succ n ih =>
    simp only [nestAt, rightNest]
    have hl : bondEmb (N := n + 3) (1 + n) (by omega) = lastBondEmb (n + 1) := by
      apply Function.Embedding.ext; intro i; apply Fin.ext
      change 1 + n + i.val = n + 1 + i.val; omega
    rw [hl, ← ih]
    congr 1
    have hcomm : ∀ (m : ℕ) (hm : 1 + m < n + 2),
        nestAt h 1 m (by omega) (Op.embed (bondEmb (N := n + 3) 0 (by omega)) h) =
          Op.embed (Fin.castSuccEmb (n := n + 2))
            (nestAt h 1 m hm (Op.embed (bondEmb (N := n + 2) 0 (by omega)) h)) := by
      intro m hm
      induction m with
      | zero =>
        simp only [nestAt, Op.embed_embed]; congr 1
      | succ m ihm =>
        have hb : bondEmb (N := n + 3) (1 + m) (by omega) =
            (bondEmb (N := n + 2) (1 + m) (by omega)).trans (Fin.castSuccEmb (n := n + 2)) := by
          apply Function.Embedding.ext; intro i; apply Fin.ext; rfl
        simp only [nestAt, opLie, Op.embed_sub, Op.embed_mul, ihm (by omega), Op.embed_embed, hb]
    exact hcomm n (by omega)

/-- Exact generalized leading term of conjugating a prefix-supported series `F` by a
double sweep placed strictly to the right of `F` (starting at site `p + 1`). -/
private theorem conj_tail_sweep_top (g z : ℂ) {N : ℕ} (p m : ℕ) (hm : 1 ≤ m)
    (hlen : p + m + 2 = N) (F : OpSeries N)
    (hF : ∀ r, InPrefix (p + 2) (coeff r F))
    (w : PauliWord N) (hlast : w ⟨N - 1, by omega⟩ ≠ .I) :
    let e : Fin (m + 1) ↪ Fin N :=
      { toFun := fun i => ⟨p + 1 + i.val, by have := i.isLt; omega⟩
        inj' := fun a b eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega) }
    w.coeff (coeff m (place e (doubleSweep g z m) * F * place e (doubleSweepInv g z m))) =
      (2 : ℂ) * w.coeff (nestAt (coeff 1 (checked g z)) (p + 1) m (by omega) (constantCoeff F)) := by
  induction m generalizing p F with
  | zero => omega
  | succ m ih =>
    intro e
    by_cases hm0 : m = 0
    · subst hm0
      -- Base case `m + 1 = 1`: `doubleSweep 1 = G^2`, `doubleSweepInv 1 = B^2`
      have hG1 : doubleSweep g z 1 = first 0 (checked g z) * first 0 (checked g z) := by
        rw [doubleSweep_succ, doubleSweep_zero, map_one, mul_one]
      have hB1 : doubleSweepInv g z 1 = first 0 (gateInverse g z) * first 0 (gateInverse g z) := by
        rw [doubleSweepInv_succ, show doubleSweepInv g z 0 = 1 by
          have h := doubleSweep_mul_inv g z 0; rwa [doubleSweep_zero, one_mul] at h,
          map_one, mul_one]
      have he_eq : (XXZAxialField.cutBond (0 : Fin 1)).trans e = bondEmb (N := N) (p + 1) (by omega) := by
        apply Function.Embedding.ext; intro i; apply Fin.ext
        fin_cases i <;> rfl
      have hf0 : coeff 0 (place e (doubleSweep g z 1)) = 1 := by
        rw [coeff_place, coeff_zero_eq_constantCoeff_apply, doubleSweep_regular, Op.embed_one]
      have hb0 : coeff 0 (place e (doubleSweepInv g z 1)) = 1 := by
        rw [coeff_place, coeff_zero_eq_constantCoeff_apply,
          show constantCoeff (doubleSweepInv g z 1) = 1 by simp [doubleSweepInv], Op.embed_one]
      have hmul1 {M : ℕ} (P Q : OpSeries M) :
          coeff 1 (P * Q) = coeff 0 P * coeff 1 Q + coeff 1 P * coeff 0 Q := by
        rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]; simp
      have hf1 : coeff 1 (place e (doubleSweep g z 1)) =
          (2 : ℂ) • Op.embed (bondEmb (N := N) (p + 1) (by omega)) (coeff 1 (checked g z)) := by
        rw [coeff_place, hG1, hmul1]
        have h10 : coeff 0 (first 0 (checked g z)) = 1 := by
          rw [coeff_place, coeff_zero_eq_constantCoeff_apply, checked_regular, Op.embed_one]
        rw [h10, one_mul, mul_one, coeff_place, Op.embed_add, Op.embed_embed, he_eq, ← two_smul ℂ]
      have hb1 : coeff 1 (place e (doubleSweepInv g z 1)) =
          -(2 : ℂ) • Op.embed (bondEmb (N := N) (p + 1) (by omega)) (coeff 1 (checked g z)) := by
        have h := congrArg (coeff 1) (show place e (doubleSweep g z 1) * place e (doubleSweepInv g z 1) = 1 by
          rw [← map_mul, doubleSweep_mul_inv, map_one])
        rw [hmul1, hf0, hb0, one_mul, mul_one, hf1, coeff_one, ite_eq_right one_ne_zero] at h
        have h' := eq_neg_of_add_eq_zero_left h
        simpa [neg_smul] using h'
      rw [hmul1, hmul1,
        show coeff 0 (place e (doubleSweep g z 1) * F) = constantCoeff F by
          rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, hf0, one_mul],
        hf0, hb0, hf1, hb1, one_mul, mul_one]
      have hF1 : w.coeff (coeff 1 F) = 0 :=
        (hF 1).coeff_eq_zero w (i := ⟨N - 1, by omega⟩) (by dsimp; omega) hlast
      simp only [PauliWord.coeff_add, hF1, zero_add, nestAt, opLie,
        show p + 1 + 0 = p + 1 by omega, coeff_zero_eq_constantCoeff_apply]
      rw [← PauliWord.coeff_add, add_comm (constantCoeff F * _),
        show (2 : ℂ) • Op.embed (bondEmb (N := N) (p + 1) (by omega)) (coeff 1 (checked g z)) *
            constantCoeff F + constantCoeff F *
            (-(2 : ℂ) • Op.embed (bondEmb (N := N) (p + 1) (by omega)) (coeff 1 (checked g z))) =
          (2 : ℂ) • (Op.embed (bondEmb (N := N) (p + 1) (by omega)) (coeff 1 (checked g z)) *
            constantCoeff F - constantCoeff F *
            Op.embed (bondEmb (N := N) (p + 1) (by omega)) (coeff 1 (checked g z))) by
          simp only [smul_mul_assoc, mul_smul_comm, neg_smul, mul_neg, sub_eq_add_neg,
            smul_add, smul_neg]]
      exact PauliWord.coeff_smul w 2 _
    · -- Inductive step `m ≥ 1`: factor `W_{m+1} = G_{p+1} * W'_m * G_{p+1}`!
      have hm_pos : 1 ≤ m := by omega
      let ef : Fin 2 ↪ Fin N := bondEmb (N := N) (p + 1) (by omega)
      let Gf : OpSeries N := place ef (checked g z)
      let Bf : OpSeries N := place ef (gateInverse g z)
      let Lf : OpSeries N := place ef (gateTail (checked g z))
      let e' : Fin (m + 1) ↪ Fin N :=
        { toFun := fun i => ⟨(p + 1) + 1 + i.val, by have := i.isLt; omega⟩
          inj' := fun a b eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega) }
      let W' : OpSeries N := place e' (doubleSweep g z m)
      let W'inv : OpSeries N := place e' (doubleSweepInv g z m)
      have hcomp_f : place e (first m (checked g z)) = Gf := by
        ext r s t; simp only [coeff_place, Op.embed_embed]; congr 2
        apply Function.Embedding.ext; intro i; apply Fin.ext
        fin_cases i <;> rfl
      have hcomp_b : place e (first m (gateInverse g z)) = Bf := by
        ext r s t; simp only [coeff_place, Op.embed_embed]; congr 2
        apply Function.Embedding.ext; intro i; apply Fin.ext
        fin_cases i <;> rfl
      have hcomp_t (H : OpSeries (m + 1)) : place e (tail H) = place e' H := by
        ext r s t; simp only [coeff_place, Op.embed_embed]; congr 2
        apply Function.Embedding.ext; intro i; apply Fin.ext
        change p + 1 + (i.val + 1) = p + 1 + 1 + i.val; omega
      have hrew : place e (doubleSweep g z (m + 1)) * F * place e (doubleSweepInv g z (m + 1)) =
          Gf * (W' * (Gf * F * Bf) * W'inv) * Bf := by
        rw [doubleSweep_succ, doubleSweepInv_succ]
        simp only [map_mul, hcomp_f, hcomp_b, hcomp_t, W', W'inv, mul_assoc]
      let C1 : OpSeries N := (Lf * F - F * Lf) * Bf
      have hGFB : Gf * F * Bf = F + X * C1 := by
        have hpart : Gf = 1 + X * Lf := by
          change place ef (checked g z) = 1 + X * place ef (gateTail (checked g z))
          conv_lhs => rw [split_gate (checked g z) (checked_regular g z)]
          rw [map_add, map_one, map_mul, place_X]
        have hinv : Gf * Bf = 1 := by rw [← map_mul, checked_mul_inverse, map_one]
        calc Gf * F * Bf = F * (Gf * Bf) + (Gf * F - F * Gf) * Bf := by noncomm_ring
          _ = F + X * C1 := by
            rw [hinv, mul_one, hpart]
            rw [add_mul, mul_add, one_mul, mul_one, ← mul_assoc F X, (PowerSeries.commute_X F).eq]
            dsimp [C1]; noncomm_ring
      have hF_comm : W' * F * W'inv = F := by
        have hcomm_all (r s : ℕ) : Commute (coeff r W') (coeff s F) := by
          rw [coeff_place]
          exact ((hF s).commute_embed e' (fun i => by change p + 2 ≤ p + 1 + 1 + i.val; omega) _).symm
        have hmove : W' * F = F * W' := by
          ext r s t; simp only [coeff_mul, Matrix.sum_apply]
          rw [← Finset.Nat.sum_antidiagonal_swap]
          exact Finset.sum_congr rfl fun (q : ℕ × ℕ) _ => congrFun (congrFun (hcomm_all q.2 q.1).eq s) t
        rw [hmove, mul_assoc, show W' * W'inv = 1 by rw [← map_mul, doubleSweep_mul_inv, map_one],
          mul_one]
      rw [hrew, hGFB, mul_add, add_mul, mul_add, add_mul, hF_comm, map_add, PauliWord.coeff_add]
      have hGf_pre (r : ℕ) : InPrefix (p + 3) (coeff r Gf) := by
        rw [coeff_place]
        have hle : p + 3 ≤ N := by omega
        simp only [InPrefix, hle, ↓reduceDIte]
        let e2 : Fin 2 ↪ Fin (p + 3) :=
          { toFun := fun i => ⟨p + 1 + i.val, by have := i.isLt; omega⟩
            inj' := fun a b eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega) }
        refine ⟨Op.embed e2 (coeff r (checked g z)), ?_⟩
        rw [Op.embed_embed]; rfl
      have hBf_pre (r : ℕ) : InPrefix (p + 3) (coeff r Bf) := by
        rw [coeff_place]
        have hle : p + 3 ≤ N := by omega
        simp only [InPrefix, hle, ↓reduceDIte]
        let e2 : Fin 2 ↪ Fin (p + 3) :=
          { toFun := fun i => ⟨p + 1 + i.val, by have := i.isLt; omega⟩
            inj' := fun a b eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega) }
        refine ⟨Op.embed e2 (coeff r (gateInverse g z)), ?_⟩
        rw [Op.embed_embed]; rfl
      have hLf_pre (r : ℕ) : InPrefix (p + 3) (coeff r Lf) := by
        rw [coeff_place]
        have hle : p + 3 ≤ N := by omega
        simp only [InPrefix, hle, ↓reduceDIte]
        let e2 : Fin 2 ↪ Fin (p + 3) :=
          { toFun := fun i => ⟨p + 1 + i.val, by have := i.isLt; omega⟩
            inj' := fun a b eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega) }
        refine ⟨Op.embed e2 (coeff r (gateTail (checked g z))), ?_⟩
        rw [Op.embed_embed]; rfl
      have hC1_pre (r : ℕ) : InPrefix (p + 3) (coeff r C1) := by
        rw [show C1 = (Lf * F - F * Lf) * Bf from rfl, coeff_mul]
        refine InPrefix.sum fun q _ => ?_
        rw [map_sub, coeff_mul, coeff_mul]
        exact ((InPrefix.sum fun s _ => (hLf_pre s.1).mul ((hF s.2).mono (by omega))).sub
          (InPrefix.sum fun s _ => ((hF s.1).mono (by omega)).mul (hLf_pre s.2))).mul (hBf_pre q.2)
      have hF_term : w.coeff (coeff (m + 1) (Gf * F * Bf)) = 0 := by
        have hpre : InPrefix (p + 3) (coeff (m + 1) (Gf * F * Bf)) := by
          rw [coeff_mul]
          refine InPrefix.sum fun q _ => ?_
          rw [coeff_mul]; simp only [Finset.sum_mul]
          refine InPrefix.sum fun s _ => ((hGf_pre s.1).mul ((hF s.2).mono (by omega))).mul (hBf_pre q.2)
        exact hpre.coeff_eq_zero w (i := ⟨N - 1, by omega⟩) (by dsimp; omega) hlast
      rw [hF_term, zero_add]
      -- Pull `X` out of `Gf * (W' * (X * C1) * W'inv) * Bf`
      have hpull : Gf * (W' * (X * C1) * W'inv) * Bf = X * (Gf * (W' * C1 * W'inv) * Bf) := by
        rw [← mul_assoc W' X, (PowerSeries.commute_X W').eq,
          mul_assoc X W' C1, mul_assoc X (W' * C1) W'inv,
          ← mul_assoc Gf X, (PowerSeries.commute_X Gf).eq]
        simp only [mul_assoc]
      rw [hpull, coeff_succ_X_mul]
      -- Apply light-cone prefix support to `Q := W' * C1 * W'inv`
      let Q := W' * C1 * W'inv
      have hQ_pre : PrefixSupported (p + 3) Q := by
        have hC1_ps : PrefixSupported (p + 3) C1 := fun r => (hC1_pre r).mono (by omega)
        have h := PrefixSupported.conj_doubleSweep_at g z m (p + 3) (p + 2) C1 hC1_ps e'
          (fun i => by change p + 1 + 1 + i.val = p + 2 + i.val; omega)
        exact h
      have hpeel : w.coeff (coeff m (Gf * Q * Bf)) = w.coeff (coeff m Q) := by
        have hgf0 : coeff 0 Gf = 1 := by
          rw [coeff_place, coeff_zero_eq_constantCoeff_apply, checked_regular, Op.embed_one]
        have hbf0 : coeff 0 Bf = 1 := by
          rw [coeff_place, coeff_zero_eq_constantCoeff_apply, gateInverse_regular, Op.embed_one]
        rw [coeff_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (m, 0)).mpr (add_zero m))]
        rw [PauliWord.coeff_add]
        have hrest : w.coeff (∑ q ∈ (Finset.antidiagonal m).erase (m, 0),
            coeff q.1 (Gf * Q) * coeff q.2 Bf) = 0 := by
          rw [pauliCoeff_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hne : q ≠ (m, 0) := (Finset.mem_erase.mp hq).1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hq).2
          have hq1_lt : q.1 < m := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          have hpre : InPrefix (N - 1) (coeff q.1 (Gf * Q) * coeff q.2 Bf) := by
            rw [coeff_mul]; simp only [Finset.sum_mul]
            refine InPrefix.sum fun s hs => ?_
            have := Finset.mem_antidiagonal.mp hs
            exact (((hGf_pre s.1).mono (by omega)).mul ((hQ_pre s.2).mono (by omega))).mul
              ((hBf_pre q.2).mono (by omega))
          exact hpre.coeff_eq_zero w (i := ⟨N - 1, by omega⟩) le_rfl hlast
        rw [hrest, add_zero, hbf0, mul_one, coeff_mul,
          ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, m)).mpr (zero_add m)),
          PauliWord.coeff_add, hgf0, one_mul]
        have hrest2 : w.coeff (∑ s ∈ (Finset.antidiagonal m).erase (0, m),
            coeff s.1 Gf * coeff s.2 Q) = 0 := by
          rw [pauliCoeff_sum]
          refine Finset.sum_eq_zero fun s hs => ?_
          have hne : s ≠ (0, m) := (Finset.mem_erase.mp hs).1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hs).2
          have hs2_lt : s.2 < m := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          have h1 : InPrefix (N - 1) (coeff s.1 Gf) := (hGf_pre s.1).mono (by omega)
          have h2 : InPrefix (N - 1) (coeff s.2 Q) := (hQ_pre s.2).mono (by omega)
          exact (h1.mul h2).coeff_eq_zero w (i := ⟨N - 1, by omega⟩) le_rfl hlast
        rw [hrest2, add_zero]
      rw [hpeel]
      have hC1_0 : constantCoeff C1 = opLie (Op.embed ef (coeff 1 (checked g z))) (constantCoeff F) := by
        dsimp [C1]
        rw [map_mul, map_sub, map_mul, map_mul,
          show constantCoeff Bf = 1 by
            rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
              gateInverse_regular, Op.embed_one],
          mul_one,
          show constantCoeff Lf = Op.embed ef (coeff 1 (checked g z)) by
            rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, gateTail, coeff_mk, zero_add]]
        rfl
      have hih := ih (p + 1) hm_pos (by omega) C1 hC1_pre
      rw [show nestAt (coeff 1 (checked g z)) (p + 1) (m + 1) (by omega) (constantCoeff F) =
          nestAt (coeff 1 (checked g z)) (p + 1 + 1) m (by omega) (constantCoeff C1) by
          rw [nestAt_succ_start, hC1_0]]
      exact hih hlast

/-- For `n ≥ 1` and `w` nontrivial on both endpoints, the order-`n` coefficient of
`sweepLog (n + 1)` equals `2 • leftNest h n` for even `n` and `0` for odd `n`. -/
private theorem coeff_sweepLog_top (g z : ℂ) (n : ℕ) (w : PauliWord (n + 2))
    (h0 : w 0 ≠ .I) (hlast : w (Fin.last (n + 1)) ≠ .I) :
    w.coeff (coeff n (sweepLog g z (n + 1))) =
      if Even n then (2 : ℂ) * w.coeff (leftNest (coeff 1 (checked g z)) n) else 0 := by
  induction n with
  | zero =>
    have hG1 : doubleSweep g z 1 = first 0 (checked g z) * first 0 (checked g z) := by
      rw [doubleSweep_succ, doubleSweep_zero, map_one, mul_one]
    have hlog0 : coeff 0 (sweepLog g z 1) = (2 : ℂ) • coeff 1 (checked g z) := by
      have h10 : coeff 0 (first 0 (checked g z)) = 1 := by
        rw [coeff_place, coeff_zero_eq_constantCoeff_apply, checked_regular, Op.embed_one]
      have h0i : coeff 0 (doubleSweepInv g z 1) = 1 := by
        rw [coeff_zero_eq_constantCoeff_apply]; simp [doubleSweepInv]
      rw [sweepLog, coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} from rfl]
      simp only [Finset.sum_singleton, coeff_physicalDerivative, h0i, mul_one, hG1]
      rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
        Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]
      dsimp only
      rw [h10, one_mul, mul_one, zero_add, one_smul, coeff_place]
      have hid : Op.embed (XXZAxialField.cutBond (0 : Fin 1)) (coeff 1 (checked g z)) =
          coeff 1 (checked g z) := by
        ext s t; simp [Op.embed_apply, XXZAxialField.cutBond]
      rw [hid]
      exact (two_smul ℂ (coeff 1 (checked g z))).symm
    simp [hlog0, leftNest, PauliWord.coeff_smul]
  | succ n ih =>
    let D := physicalDerivative (checked g z) * gateInverse g z
    let h := coeff 1 (checked g z)
    let w' : PauliWord (n + 3) := w
    rw [sweepLog_succ, map_add, map_add, PauliWord.coeff_add, PauliWord.coeff_add]
    have ht1 : w'.coeff (coeff (n + 1) (first (n + 1) D)) = 0 :=
      (first_const_inPrefix2 D (n + 1)).coeff_eq_zero w' (i := Fin.last (n + 2)) (by simp) hlast
    rw [ht1, zero_add]
    -- Term 3: exact `2 * w'.coeff (rightNest h (n + 1))`
    have ht3 : w'.coeff (coeff (n + 1) (first (n + 1) (checked g z) *
        (tail (doubleSweep g z (n + 1)) * first (n + 1) D * tail (doubleSweepInv g z (n + 1))) *
        first (n + 1) (gateInverse g z))) =
        (2 : ℂ) * w'.coeff (rightNest h (n + 1)) := by
      let Q := tail (doubleSweep g z (n + 1)) * first (n + 1) D * tail (doubleSweepInv g z (n + 1))
      have hQ_pre : PrefixSupported 2 Q := by
        have hD_pre : PrefixSupported 2 (first (n + 1) D) :=
          fun r => (first_const_inPrefix2 D r).mono (by omega)
        exact PrefixSupported.conj_doubleSweep_at g z (n + 1) 2 1 (first (n + 1) D) hD_pre
          (Fin.succEmb (n + 2)) (fun i => by simp; omega)
      have hpeel : w'.coeff (coeff (n + 1) (first (n + 1) (checked g z) * Q *
          first (n + 1) (gateInverse g z))) = w'.coeff (coeff (n + 1) Q) := by
        have hf0 : coeff 0 (first (n + 1) (checked g z)) = 1 := by
          rw [coeff_place, coeff_zero_eq_constantCoeff_apply, checked_regular, Op.embed_one]
        have hb0 : coeff 0 (first (n + 1) (gateInverse g z)) = 1 := by
          rw [coeff_place, coeff_zero_eq_constantCoeff_apply, gateInverse_regular, Op.embed_one]
        rw [coeff_mul, ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (n + 1, 0)).mpr (add_zero (n + 1))),
          PauliWord.coeff_add, hb0, mul_one]
        have hrest : w'.coeff (∑ q ∈ (Finset.antidiagonal (n + 1)).erase (n + 1, 0),
            coeff q.1 (first (n + 1) (checked g z) * Q) * coeff q.2 (first (n + 1) (gateInverse g z))) = 0 := by
          rw [pauliCoeff_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hne : q ≠ (n + 1, 0) := (Finset.mem_erase.mp hq).1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hq).2
          have hq1_lt : q.1 < n + 1 := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          have hpre : InPrefix (n + 2) (coeff q.1 (first (n + 1) (checked g z) * Q) *
              coeff q.2 (first (n + 1) (gateInverse g z))) := by
            rw [coeff_mul]; simp only [Finset.sum_mul]
            refine InPrefix.sum fun s hs => ?_
            have := Finset.mem_antidiagonal.mp hs
            exact (((first_const_inPrefix2 _ s.1).mono (by omega)).mul ((hQ_pre s.2).mono (by omega))).mul
              ((first_const_inPrefix2 _ q.2).mono (by omega))
          exact hpre.coeff_eq_zero w' (i := Fin.last (n + 2)) (by simp) hlast
        rw [hrest, add_zero, coeff_mul,
          ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, n + 1)).mpr (zero_add (n + 1))),
          PauliWord.coeff_add, hf0, one_mul]
        have hrest2 : w'.coeff (∑ s ∈ (Finset.antidiagonal (n + 1)).erase (0, n + 1),
            coeff s.1 (first (n + 1) (checked g z)) * coeff s.2 Q) = 0 := by
          rw [pauliCoeff_sum]
          refine Finset.sum_eq_zero fun s hs => ?_
          have hne : s ≠ (0, n + 1) := (Finset.mem_erase.mp hs).1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hs).2
          have hs2_lt : s.2 < n + 1 := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          have h1 : InPrefix (n + 2) (coeff s.1 (first (n + 1) (checked g z))) :=
            (first_const_inPrefix2 _ s.1).mono (by omega)
          have h2 : InPrefix (n + 2) (coeff s.2 Q) := (hQ_pre s.2).mono (by omega)
          exact (h1.mul h2).coeff_eq_zero w' (i := Fin.last (n + 2)) (by simp) hlast
        rw [hrest2, add_zero]
      rw [hpeel]
      have htop := conj_tail_sweep_top g z (N := n + 3) 0 (n + 1) (by omega) (by omega)
        (first (n + 1) D) (first_const_inPrefix2 D) w' hlast
      have hD0 : constantCoeff (first (n + 1) D) = Op.embed (bondEmb (N := n + 3) 0 (by omega)) h := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply]
        have : constantCoeff D = h := by
          dsimp [D]
          rw [map_mul, gateInverse_regular, mul_one, ← coeff_zero_eq_constantCoeff_apply,
            coeff_physicalDerivative]
          simp [h]
        rw [this]; congr 1
        apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
      have htail_eq (H : OpSeries (n + 2)) :
          place ({ toFun := fun i => ⟨0 + 1 + i.val, by have := i.isLt; omega⟩
                   inj' := fun a b eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega) } :
            Fin (n + 2) ↪ Fin (n + 3)) H = tail H := by
        ext r s t; simp only [coeff_place]; congr 1
        apply Function.Embedding.ext; intro i; apply Fin.ext
        change 0 + 1 + i.val = i.val + 1; omega
      change w'.coeff (coeff (n + 1) (tail (doubleSweep g z (n + 1)) * first (n + 1) D *
          tail (doubleSweepInv g z (n + 1)))) = _
      rw [← htail_eq (doubleSweep g z (n + 1)), ← htail_eq (doubleSweepInv g z (n + 1))]
      refine htop.trans ?_
      have hnest : nestAt h (0 + 1) (n + 1) (by omega) (constantCoeff (first (n + 1) D)) =
          rightNest h (n + 1) := by
        rw [hD0]
        simpa only [zero_add] using nestAt_eq_rightNest h (n + 1)
      exact congrArg ((2 : ℂ) * w'.coeff ·) hnest
    -- Term 2: `w'.coeff (coeff (n + 1) (first G * tail (sweepLog (n + 1)) * first B))`
    have ht2 : w'.coeff (coeff (n + 1) (first (n + 1) (checked g z) *
        tail (sweepLog g z (n + 1)) * first (n + 1) (gateInverse g z))) =
        w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
          (Op.embed (Fin.succEmb (n + 2)) (coeff n (sweepLog g z (n + 1))))) := by
      let S := tail (sweepLog g z (n + 1))
      have hG : first (n + 1) (checked g z) = 1 + X * first (n + 1) (gateTail (checked g z)) := by
        conv_lhs => rw [split_gate (checked g z) (checked_regular g z)]
        rw [map_add, map_one, map_mul, place_X]
      have hinv : first (n + 1) (checked g z) * first (n + 1) (gateInverse g z) = 1 := by
        rw [← map_mul, checked_mul_inverse, map_one]
      have hexp : first (n + 1) (checked g z) * S * first (n + 1) (gateInverse g z) =
          S + X * ((first (n + 1) (gateTail (checked g z)) * S -
            S * first (n + 1) (gateTail (checked g z))) * first (n + 1) (gateInverse g z)) := by
        calc _ = S * (first (n + 1) (checked g z) * first (n + 1) (gateInverse g z)) +
              (first (n + 1) (checked g z) * S - S * first (n + 1) (checked g z)) *
                first (n + 1) (gateInverse g z) := by noncomm_ring
          _ = _ := by
            rw [hinv, mul_one, hG, add_mul, mul_add, one_mul, mul_one, ← mul_assoc S X,
              (PowerSeries.commute_X S).eq]
            noncomm_ring
      rw [hexp, map_add, PauliWord.coeff_add]
      have hS0 : w'.coeff (coeff (n + 1) S) = 0 := by
        rw [coeff_place]
        have : w' = Fin.cons (w' 0) (Fin.tail w') := (Fin.cons_self_tail w').symm
        rw [this, coeff_tail_word, ite_eq_right h0]
      rw [hS0, zero_add, coeff_succ_X_mul]
      have hpeel_comm (k' : ℕ) (hk' : k' ≤ n)
          (A : Op Spin (Fin (n + 2))) (hA : A ∈ Chain.rangeLE Spin .openFree (n + 2) (k' + 2))
          (B : Op Spin (Fin 2)) :
          w'.coeff (coeff (n - k') ((first (n + 1) (gateTail (checked g z)) *
              C (Op.embed (Fin.succEmb (n + 2)) A) -
              C (Op.embed (Fin.succEmb (n + 2)) A) * first (n + 1) (gateTail (checked g z))) *
            first (n + 1) (gateInverse g z))) =
          if k' = n then w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (Op.embed (Fin.succEmb (n + 2)) A)) else 0 := by
        by_cases heq : k' = n
        · subst k'
          simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_sub,
            constantCoeff_C,
            show constantCoeff (first (n + 1) (gateInverse g z)) = 1 by
              rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply,
                gateInverse_regular, Op.embed_one],
            mul_one,
            show constantCoeff (first (n + 1) (gateTail (checked g z))) =
              Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h by
              rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, gateTail, coeff_mk, zero_add],
            opLie, ↓reduceIte]
        · simp only [heq, ↓reduceIte]
          induction hA using Submodule.span_induction with
          | zero => simp [Op.embed_zero]
          | add X Y _ _ hX hY =>
            rw [Op.embed_add, map_add, mul_add, add_mul,
              show ∀ a b c d : OpSeries (n + 3), (a + b) - (c + d) = (a - c) + (b - d) by
                intro a b c d; abel, add_mul, map_add, PauliWord.coeff_add, hX, hY, add_zero]
          | smul c X _ hX =>
            rw [Op.embed_smul, C_smul_op, mul_smul_comm, smul_mul_assoc, ← smul_sub,
              smul_mul_assoc, coeff_smul_op, PauliWord.coeff_smul, hX, mul_zero]
          | mem X hX =>
            rcases hX with rfl | ⟨l, hlN, hld, j, hj, B', rfl⟩
            · rw [Op.embed_one, map_one, mul_one, one_mul, sub_self, zero_mul, map_zero,
                PauliWord.coeff_zero]
            · simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              by_cases hj0 : j.val = 0
              · -- `j = 0`: `A` lies in `[1, k' + 2] ⊆ [0, n + 1]`, misses `Fin.last (n + 2)`!
                have hA_pre : InPrefix (n + 2)
                    (Op.embed (Fin.succEmb (n + 2)) (Op.embed (Chain.shift j hlN) B')) := by
                  rw [Op.embed_embed]
                  have hle : n + 2 ≤ n + 3 := by omega
                  simp only [InPrefix, hle, ↓reduceDIte]
                  let e' : Fin l ↪ Fin (n + 2) :=
                    { toFun := fun i => ⟨1 + i.val, by have := i.isLt; omega⟩
                      inj' := fun a b eq => Fin.ext (by
                        have := congrArg Fin.val eq; dsimp at this; omega) }
                  refine ⟨Op.embed e' B', ?_⟩
                  rw [Op.embed_embed]; congr 1; apply Function.Embedding.ext; intro i; apply Fin.ext
                  change (j.val + i.val) % (n + 2) + 1 = 1 + i.val
                  rw [hj0, zero_add, Nat.mod_eq_of_lt (by have := i.isLt; omega), add_comm]
                have hpre : InPrefix (n + 2) (coeff (n - k') ((first (n + 1) (gateTail (checked g z)) *
                    C (Op.embed (Fin.succEmb (n + 2)) (Op.embed (Chain.shift j hlN) B')) -
                    C (Op.embed (Fin.succEmb (n + 2)) (Op.embed (Chain.shift j hlN) B')) *
                      first (n + 1) (gateTail (checked g z))) *
                    first (n + 1) (gateInverse g z))) := by
                  rw [coeff_mul]
                  refine InPrefix.sum fun p _ => ?_
                  rw [map_sub, coeff_mul, coeff_mul]
                  exact ((InPrefix.sum fun s _ => by
                    by_cases hs2 : s.2 = 0
                    · rw [hs2, coeff_C, ite_eq_left rfl]
                      exact ((first_const_inPrefix2 _ s.1).mono (by omega)).mul hA_pre
                    · simp only [coeff_C, hs2, ↓reduceIte, mul_zero]; exact InPrefix.zero).sub
                    (InPrefix.sum fun s _ => by
                      by_cases hs1 : s.1 = 0
                      · rw [hs1, coeff_C, ite_eq_left rfl]
                        exact hA_pre.mul ((first_const_inPrefix2 _ s.2).mono (by omega))
                      · simp only [coeff_C, hs1, ↓reduceIte, zero_mul]; exact InPrefix.zero)).mul
                    ((first_const_inPrefix2 _ p.2).mono (by omega))
                exact hpre.coeff_eq_zero w' (i := Fin.last (n + 2)) (by simp) hlast
              · -- `j ≥ 1`: disjoint from `{0, 1}`, commutator is identically `0`!
                have hdisj : ∀ a : Fin 2, ∀ b : Fin l,
                    XXZAxialField.cutBond (0 : Fin (n + 2)) a ≠
                      ((Chain.shift j hlN).trans (Fin.succEmb (n + 2))) b := by
                  intro a b eq
                  have hlt : j.val + b.val < n + 2 := by have := b.isLt; omega
                  have hv : (XXZAxialField.cutBond (0 : Fin (n + 2)) a).val =
                      (j.val + b.val) % (n + 2) + 1 := congrArg Fin.val eq
                  rw [Nat.mod_eq_of_lt hlt] at hv
                  fin_cases a
                  · change 0 = j.val + b.val + 1 at hv; omega
                  · change 1 = j.val + b.val + 1 at hv; omega
                have hcomm_L : first (n + 1) (gateTail (checked g z)) *
                    C (Op.embed (Fin.succEmb (n + 2)) (Op.embed (Chain.shift j hlN) B')) =
                    C (Op.embed (Fin.succEmb (n + 2)) (Op.embed (Chain.shift j hlN) B')) *
                    first (n + 1) (gateTail (checked g z)) := by
                  ext r; simp only [coeff_mul, coeff_C, mul_ite, mul_zero, ite_mul, zero_mul]
                  rw [Finset.sum_eq_single (r, 0), Finset.sum_eq_single (0, r)]
                  · simp only [↓reduceIte, coeff_place, Op.embed_embed]
                    exact congrFun (congrFun (XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint
                      _ _ hdisj _ _).eq _) _
                  · intro s hs hne; have := Finset.mem_antidiagonal.mp hs
                    simp [show s.1 ≠ 0 from fun h0 => hne (Prod.ext h0 (by omega))]
                  · intro h; simp at h
                  · intro s hs hne; have := Finset.mem_antidiagonal.mp hs
                    simp [show s.2 ≠ 0 from fun h0 => hne (Prod.ext (by omega) h0)]
                  · intro h; simp at h
                rw [hcomm_L, sub_self, zero_mul, map_zero, PauliWord.coeff_zero]
      -- Assemble `coeff n ((first L * S - S * first L) * first B)` cleanly using `hpeel_comm`
      have hrewrite : coeff n ((first (n + 1) (gateTail (checked g z)) * S -
            S * first (n + 1) (gateTail (checked g z))) * first (n + 1) (gateInverse g z)) =
          ∑ d ∈ Finset.range (n + 1), coeff (n - d)
            ((first (n + 1) (gateTail (checked g z)) * C (coeff d S) -
              C (coeff d S) * first (n + 1) (gateTail (checked g z))) *
            first (n + 1) (gateInverse g z)) := by
        rw [sub_mul, map_sub, triple_coeff_expand,
          show S * first (n + 1) (gateTail (checked g z)) * first (n + 1) (gateInverse g z) =
            1 * S * (first (n + 1) (gateTail (checked g z)) * first (n + 1) (gateInverse g z)) by
            rw [one_mul, mul_assoc],
          triple_coeff_expand, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [one_mul, ← mul_assoc, sub_mul, map_sub]
      rw [show (first (n + 1) (gateTail (checked g z)) * S -
            S * first (n + 1) (gateTail (checked g z))) * first (n + 1) (gateInverse g z) =
          (first (n + 1) (gateTail (checked g z)) * S -
            S * first (n + 1) (gateTail (checked g z))) * first (n + 1) (gateInverse g z) from rfl]
      calc w'.coeff (coeff n ((first (n + 1) (gateTail (checked g z)) * S -
              S * first (n + 1) (gateTail (checked g z))) * first (n + 1) (gateInverse g z)))
          = ∑ d ∈ Finset.range (n + 1), w'.coeff (coeff (n - d)
              ((first (n + 1) (gateTail (checked g z)) * C (coeff d S) -
                C (coeff d S) * first (n + 1) (gateTail (checked g z))) *
              first (n + 1) (gateInverse g z))) := by rw [hrewrite, pauliCoeff_sum]
        _ = ∑ d ∈ Finset.range (n + 1),
              if d = n then w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
                (Op.embed (Fin.succEmb (n + 2)) (coeff n (sweepLog g z (n + 1))))) else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            rw [show coeff d S = Op.embed (Fin.succEmb (n + 2)) (coeff d (sweepLog g z (n + 1))) from
              coeff_place _ _ _]
            have := hpeel_comm d hdn _ (sweepLog_mem_rangeLE g z (n + 1) d) h
            by_cases h : d = n
            · subst h; simpa using this
            · simpa [h] using this
        _ = _ := by simp [Finset.mem_range]
    -- Apply Pauli expansion of `coeff n (sweepLog (n + 1))` to show `opLie h₀ (tail M)` only reads full-span words!
    rw [ht2, ht3]
    have hcoeff_spread (M : Op Spin (Fin (n + 2))) :
        w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
          (Op.embed (Fin.succEmb (n + 2)) M)) =
        (if Even n then (2 : ℂ) * w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
          (Op.embed (Fin.succEmb (n + 2)) (leftNest h n))) else 0) → True := fun _ => trivial
    clear hcoeff_spread
    have hspread_eq (M : Op Spin (Fin (n + 2)))
        (hM : ∀ v : PauliWord (n + 2), v 0 ≠ .I → v (Fin.last (n + 1)) ≠ .I → v.coeff M = 0) :
        w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
          (Op.embed (Fin.succEmb (n + 2)) M)) = 0 := by
      have hexp : M = ∑ v : PauliWord (n + 2), v.coeff M • v.matrix := by
        clear hM
        have hfull : M ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix (n + 2))) := by
          rw [PauliWord.span_all]; exact Submodule.mem_top
        induction hfull using Submodule.span_induction with
        | mem B hB =>
          obtain ⟨u, rfl⟩ := hB
          simp [PauliWord.coeff_matrix]
        | zero => simp
        | add X Y _ _ hX hY =>
          calc X + Y = (∑ v : PauliWord (n + 2), v.coeff X • v.matrix) +
                (∑ v : PauliWord (n + 2), v.coeff Y • v.matrix) := by rw [← hX, ← hY]
            _ = ∑ v : PauliWord (n + 2), v.coeff (X + Y) • v.matrix := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [PauliWord.coeff_add, add_smul]
        | smul c X _ hX =>
          calc c • X = c • ∑ v : PauliWord (n + 2), v.coeff X • v.matrix := by rw [← hX]
            _ = ∑ v : PauliWord (n + 2), v.coeff (c • X) • v.matrix := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [PauliWord.coeff_smul, mul_smul]
      rw [hexp]
      have hemb_sum : Op.embed (Fin.succEmb (n + 2)) (∑ v : PauliWord (n + 2), v.coeff M • v.matrix) =
          ∑ v : PauliWord (n + 2), Op.embed (Fin.succEmb (n + 2)) (v.coeff M • v.matrix) :=
        map_sum (XYZZeroField.embedRing (Fin.succEmb (n + 2))) _ _
      rw [hemb_sum,
        show opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (∑ v : PauliWord (n + 2), Op.embed (Fin.succEmb (n + 2)) (v.coeff M • v.matrix)) =
          ∑ v : PauliWord (n + 2), v.coeff M •
            opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
              (Op.embed (Fin.succEmb (n + 2)) v.matrix) by
          simp only [opLie, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
            Op.embed_smul, mul_smul_comm, smul_mul_assoc, smul_sub],
        pauliCoeff_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [PauliWord.coeff_smul]
      by_cases hv0 : v 0 = .I
      · have hcomm : Commute (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (Op.embed (Fin.succEmb (n + 2)) v.matrix) := by
          rw [PauliWord.embed_matrix (Fin.succEmb (n + 2)) v (Fin.cons .I v)
            (fun i => by simp) (fun i hi => by
              cases i using Fin.cases with
              | zero => rfl
              | succ j => exact absurd ⟨j, rfl⟩ hi)]
          let e_rest : Fin (n + 1) ↪ Fin (n + 3) := (Fin.succEmb (n + 1)).trans (Fin.succEmb (n + 2))
          rw [← PauliWord.embed_matrix e_rest (Fin.tail v) (Fin.cons .I v)
            (fun i => rfl) (fun i hi => by
              cases i using Fin.cases with
              | zero => rfl
              | succ j =>
                cases j using Fin.cases with
                | zero => exact hv0
                | succ r => exact absurd ⟨r, rfl⟩ hi)]
          exact XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _
            (fun a b eq => by
              have hv := congrArg Fin.val eq
              fin_cases a <;> simp [XXZAxialField.cutBond, e_rest] at hv) _ _
        have : opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (Op.embed (Fin.succEmb (n + 2)) v.matrix) = 0 := by
          simp [opLie, hcomm.eq]
        rw [this, PauliWord.coeff_zero, mul_zero]
      · by_cases hvl : v (Fin.last (n + 1)) = .I
        · have hpre : InPrefix (n + 2)
              (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
                (Op.embed (Fin.succEmb (n + 2)) v.matrix)) := by
            have hv_pre : InPrefix (n + 2) (Op.embed (Fin.succEmb (n + 2)) v.matrix) := by
              have hle : n + 2 ≤ n + 3 := by omega
              simp only [InPrefix, hle, ↓reduceDIte]
              let u : PauliWord (n + 2) := Fin.cons .I (fun i : Fin (n + 1) => v i.castSucc)
              refine ⟨u.matrix, ?_⟩
              rw [PauliWord.embed_matrix (Fin.succEmb (n + 2)) v (Fin.cons .I v)
                  (fun i => by simp) (fun i hi => by
                    cases i using Fin.cases with
                    | zero => rfl
                    | succ j => exact absurd ⟨j, rfl⟩ hi),
                PauliWord.embed_matrix (prefixEmb hle) u (Fin.cons .I v)
                  (fun i => by cases i using Fin.cases <;> rfl)
                  (fun i hi => by
                    have hli : i = Fin.last (n + 2) := Fin.ext (by
                      by_contra hne
                      simp only [Fin.val_last] at hne
                      exact hi ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩)
                    subst hli; exact hvl)]
            have hh_pre : InPrefix (n + 2) (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h) := by
              simpa [coeff_place, coeff_C] using (first_const_inPrefix2 (C h) 0).mono (by omega : 2 ≤ n + 2)
            exact (hh_pre.mul hv_pre).sub (hv_pre.mul hh_pre)
          rw [hpre.coeff_eq_zero w' (i := Fin.last (n + 2)) (by simp) hlast, mul_zero]
        · rw [hM v hv0 hvl, zero_mul]
    have hdiff : w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
          (Op.embed (Fin.succEmb (n + 2)) (coeff n (sweepLog g z (n + 1))))) =
        (if Even n then (2 : ℂ) * w'.coeff (leftNest h (n + 1)) else 0) := by
      let target := if Even n then (2 : ℂ) • leftNest h n else (0 : Op Spin (Fin (n + 2)))
      have hzero : w'.coeff (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (Op.embed (Fin.succEmb (n + 2)) (coeff n (sweepLog g z (n + 1)) - target))) = 0 := by
        refine hspread_eq _ fun v hv0 hvl => ?_
        rw [PauliWord.coeff_sub, ih v hv0 hvl]
        by_cases hev : Even n
        · simp [target, hev, PauliWord.coeff_smul, h]
        · simp [target, hev]
      have hsub : opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (Op.embed (Fin.succEmb (n + 2)) (coeff n (sweepLog g z (n + 1)) - target)) =
          opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (Op.embed (Fin.succEmb (n + 2)) (coeff n (sweepLog g z (n + 1)))) -
          opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) h)
            (Op.embed (Fin.succEmb (n + 2)) target) := by
        simp only [opLie, Op.embed_sub, mul_sub, sub_mul]; abel
      rw [hsub, PauliWord.coeff_sub, sub_eq_zero] at hzero
      rw [hzero]
      by_cases hev : Even n
      · simp only [target, hev, ↓reduceIte, Op.embed_smul, opLie, mul_smul_comm, smul_mul_assoc,
          ← smul_sub, PauliWord.coeff_smul, leftNest]
      · simp [target, hev, opLie]
    rw [hdiff, show rightNest h (n + 1) = ((-1 : ℂ) ^ (n + 1)) • leftNest h (n + 1) by
        rw [leftNest_eq_rightNest h (n + 1), smul_smul, ← pow_add,
          show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul,
          show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul],
      PauliWord.coeff_smul]
    by_cases hev : Even n
    · have hodd : ¬ Even (n + 1) := by rwa [Nat.even_add_one, not_not]
      have hpow : (-1 : ℂ) ^ (n + 1) = -1 := by
        obtain ⟨k, hk⟩ := hev; rw [show n + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
      simp [hev, hodd, hpow]
    · have hev' : Even (n + 1) := Nat.even_add_one.mpr hev
      have hpow : (-1 : ℂ) ^ (n + 1) = 1 := by
        obtain ⟨k, hk⟩ := hev'; rw [show n + 1 = 2 * k by omega, pow_mul]; norm_num
      simp [hev, hev', hpow, w', h]

/-! ### Alternating X/Y–Z Pauli front word evaluation -/

private def side : Bool → Pauli
  | false => .X
  | true => .Y

private def frontWord : (n : ℕ) → Bool → PauliWord (n + 2)
  | 0, b => ![side b, side b]
  | n + 1, b => Fin.cons (side b) (Fin.cons .Z (Fin.tail (frontWord n (!b))))

private theorem frontWord_first (n : ℕ) (b : Bool) : frontWord n b 0 = side b := by
  cases n <;> rfl

private theorem frontWord_last (n : ℕ) (b : Bool) :
    frontWord n b (Fin.last (n + 1)) ≠ .I := by
  induction n generalizing b with
  | zero => cases b <;> decide
  | succ n ih => exact ih (!b)

private theorem checked_one_pauli (g z : ℂ) :
    coeff 1 (checked g z) =
      ((1 + g) / 2) • PauliWord.matrix (![.X, .X] : PauliWord 2) +
      ((1 - g) / 2) • PauliWord.matrix (![.Y, .Y] : PauliWord 2) +
      (z / 2) • PauliWord.matrix (![.Z, .Z] : PauliWord 2) +
      (z / 2) • (1 : Op Spin (Fin 2)) := by
  ext s t
  have vec (v : Fin 2 → Spin) : ∃ a b, v = ![a, b] := by
    refine ⟨v 0, v 1, funext fun i => ?_⟩
    fin_cases i <;> rfl
  obtain ⟨a, b, rfl⟩ := vec s
  obtain ⟨c, d, rfl⟩ := vec t
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [checked_coeff, XYZZeroField.weights, XYZZeroField.Weights.matrix, parallelSeries_one, coeff_one_mul,
      parallelSeries_zero, PauliWord.matrix, PauliString.toOp, Pauli.matrix,
      Fin.prod_univ_two, Matrix.one_apply, funext_iff, Fin.forall_fin_succ] <;> ring

private theorem opLie_pair_coeff {n : ℕ} (a x y : Pauli) (v : PauliWord n)
    (M : Op Spin (Fin (n + 1))) :
    PauliWord.coeff (Fin.cons x (Fin.cons y v) : PauliWord (n + 2))
        (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 1)))
          (PauliWord.matrix (![a, a] : PauliWord 2))) (Op.embed (Fin.succEmb (n + 1)) M)) =
      (x.phase a * y.phase a - a.phase x * a.phase y) *
        (if x.combine a = .I then
          PauliWord.coeff (Fin.cons (y.combine a) v : PauliWord (n + 1)) M else 0) := by
  let c (w : PauliWord (n + 2)) := w.coeff (Op.embed (Fin.succEmb (n + 1)) M)
  have hbond : XXZAxialField.cutBond (0 : Fin (n + 1)) =
      Chain.shift (0 : Fin (n + 2)) (by omega : 2 ≤ n + 2) := by
    apply Function.Embedding.ext; intro i; fin_cases i <;>
      simp [XXZAxialField.cutBond, Chain.shift, Chain.offset, Nat.mod_eq_of_lt]
  have heq : Op.embed (XXZAxialField.cutBond (0 : Fin (n + 1)))
        (PauliWord.matrix (![a, a] : PauliWord 2)) =
      Op.embed (Chain.shift (0 : Fin (n + 2)) (by omega : 2 ≤ n + 2))
        (XXZ.NoHigherLocalCharges.ZeroField.bondPair a) := by
    rw [hbond]; rfl
  rw [opLie, heq, XXZ.NoHigherLocalCharges.ZeroField.embed_shift_word, PauliWord.response_eq]
  change NoHigherLocalCharges.IsingMixed.termResponse c _ _ = _
  rw [show (fun _ : Fin 2 => a) = (![a, a] : Fin 2 → Pauli) by funext i; fin_cases i <;> rfl]
  rw [RankOnePeriodic.response_left_raw]
  exact congrArg (_ * ·) (coeff_tail_word _ _ M)

private theorem frontWord_leftNest_ne_zero (g z : ℂ) (plus : 1 + g ≠ 0) (minus : 1 - g ≠ 0)
    (k : ℕ) (b : Bool) :
    (frontWord k b).coeff (leftNest (coeff 1 (checked g z)) k) ≠ 0 := by
  induction k generalizing b with
  | zero =>
    rw [leftNest, checked_one_pauli]
    have hid : (1 : Op Spin (Fin 2)) = PauliWord.matrix (![.I, .I] : PauliWord 2) := by
      have : (![.I, .I] : PauliWord 2) = fun _ => .I := by funext i; fin_cases i <;> rfl
      rw [this, PauliWord.identity_matrix]
    rw [hid]
    cases b <;> simp [frontWord, side, PauliWord.coeff_add, PauliWord.coeff_smul,
      funext_iff, Fin.forall_fin_succ, plus, minus]
  | succ n ih =>
    rw [leftNest]
    have hadd (A B : Op Spin (Fin 2)) (M : Op Spin (Fin (n + 2))) :
        opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) (A + B))
          (Op.embed (Fin.succEmb (n + 2)) M) =
        opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) A)
          (Op.embed (Fin.succEmb (n + 2)) M) +
        opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) B)
          (Op.embed (Fin.succEmb (n + 2)) M) := by
      simp only [opLie, Op.embed_add, add_mul, mul_add]; abel
    have hsmul (c : ℂ) (A : Op Spin (Fin 2)) (M : Op Spin (Fin (n + 2))) :
        opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) (c • A))
          (Op.embed (Fin.succEmb (n + 2)) M) =
        c • opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) A)
          (Op.embed (Fin.succEmb (n + 2)) M) := by
      simp only [opLie, Op.embed_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
    have hone (M : Op Spin (Fin (n + 2))) :
        opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) 1)
          (Op.embed (Fin.succEmb (n + 2)) M) = 0 := by
      simp [opLie, Op.embed_one]
    change PauliWord.coeff (Fin.cons (side b) (Fin.cons .Z (Fin.tail (frontWord n (!b)))))
      (opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) (coeff 1 (checked g z)))
        (Op.embed (Fin.succEmb (n + 2)) (leftNest (coeff 1 (checked g z)) n))) ≠ 0
    have hout : opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2))) (coeff 1 (checked g z)))
          (Op.embed (Fin.succEmb (n + 2)) (leftNest (coeff 1 (checked g z)) n)) =
        opLie (Op.embed (XXZAxialField.cutBond (0 : Fin (n + 2)))
          (((1 + g) / 2) • PauliWord.matrix (![.X, .X] : PauliWord 2) +
           ((1 - g) / 2) • PauliWord.matrix (![.Y, .Y] : PauliWord 2) +
           (z / 2) • PauliWord.matrix (![.Z, .Z] : PauliWord 2) +
           (z / 2) • (1 : Op Spin (Fin 2))))
          (Op.embed (Fin.succEmb (n + 2)) (leftNest (coeff 1 (checked g z)) n)) := by
      conv_lhs => arg 1; arg 2; rw [checked_one_pauli]
    rw [hout, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul, hone, smul_zero, add_zero]
    simp only [PauliWord.coeff_add, PauliWord.coeff_smul, opLie_pair_coeff]
    have hfac :
        ((1 + g) / 2) * (((side b).phase .X * Pauli.Z.phase .X - Pauli.X.phase (side b) * Pauli.X.phase .Z) *
          if (side b).combine .X = .I then PauliWord.coeff (Fin.cons (Pauli.Z.combine .X) (Fin.tail (frontWord n (!b)))) (leftNest (coeff 1 (checked g z)) n) else 0) +
        ((1 - g) / 2) * (((side b).phase .Y * Pauli.Z.phase .Y - Pauli.Y.phase (side b) * Pauli.Y.phase .Z) *
          if (side b).combine .Y = .I then PauliWord.coeff (Fin.cons (Pauli.Z.combine .Y) (Fin.tail (frontWord n (!b)))) (leftNest (coeff 1 (checked g z)) n) else 0) +
        (z / 2) * (((side b).phase .Z * Pauli.Z.phase .Z - Pauli.Z.phase (side b) * Pauli.Z.phase .Z) *
          if (side b).combine .Z = .I then PauliWord.coeff (Fin.cons (Pauli.Z.combine .Z) (Fin.tail (frontWord n (!b)))) (leftNest (coeff 1 (checked g z)) n) else 0) =
        (if b then -(1 - g) * Complex.I else (1 + g) * Complex.I) *
          (frontWord n (!b)).coeff (leftNest (coeff 1 (checked g z)) n) := by
      have hcons : Fin.cons (side (!b)) (Fin.tail (frontWord n (!b))) = frontWord n (!b) := by
        rw [← frontWord_first n (!b), Fin.cons_self_tail]
      cases b <;> (dsimp only [Bool.not, side] at hcons; norm_num [side, Pauli.phase, Pauli.combine, hcons]; ring)
    rw [hfac]
    apply mul_ne_zero _ (ih (!b))
    cases b
    · exact mul_ne_zero plus Complex.I_ne_zero
    · exact mul_ne_zero (neg_ne_zero.mpr minus) Complex.I_ne_zero

/-- Exact lower bound on the open-chain range of `openCharge g z N (2 * m)`:
for `1 + g ≠ 0`, `1 - g ≠ 0`, and `N ≥ 2 * (2 * m + 2)`, it does not belong to
`Chain.rangeLE Spin .openFree N (2 * m + 1)`. -/
theorem openCharge_not_mem_rangeLE (g z : ℂ) (plus : 1 + g ≠ 0) (minus : 1 - g ≠ 0)
    {N m : ℕ} (hroom : 2 * (2 * m + 2) ≤ N) :
    openCharge g z N (2 * m) ∉ Chain.rangeLE Spin .openFree N (2 * m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let wb : PauliWord (2 * m + 2) := frontWord (2 * m) false
  let wr : PauliWord (n + 1) := placeWordRight (by omega : 2 * m + 2 ≤ n + 1) wb
  have hfirst_b : wb 0 ≠ .I := by dsimp only [wb]; rw [frontWord_first]; decide
  have hlast_b : wb (Fin.last (2 * m + 1)) ≠ .I := frontWord_last (2 * m) false
  have hlast_r : wr (Fin.last n) ≠ .I := by
    simp only [wr, placeWordRight, Fin.val_last]
    rw [dite_eq_left (by omega)]
    have : (⟨n - (n + 1 - (2 * m + 2)), by omega⟩ : Fin (2 * m + 2)) = Fin.last (2 * m + 1) :=
      Fin.ext (by dsimp; omega)
    rw [this]; exact hlast_b
  have hnot_within : ¬ wr.Within (2 * m + 1) := by
    rintro (allI | ⟨start, hs⟩)
    · exact hlast_r (allI _)
    · let i1 : Fin (n + 1) := ⟨n + 1 - (2 * m + 2), by omega⟩
      have hi1 : wr i1 ≠ .I := by
        simp only [wr, placeWordRight, i1]; rw [dite_eq_left (le_refl _)]
        have : (⟨n + 1 - (2 * m + 2) - (n + 1 - (2 * m + 2)), by omega⟩ : Fin (2 * m + 2)) = 0 :=
          Fin.ext (by dsimp; omega)
        rw [this]; exact hfirst_b
      obtain ⟨d1, hd1, heq1⟩ := hs i1 hi1
      obtain ⟨d2, hd2, heq2⟩ := hs (Fin.last n) hlast_r
      have h1 : (start.val + d1) % (n + 1) = n + 1 - (2 * m + 2) := by
        simpa [Chain.offset, i1] using (congrArg Fin.val heq1).symm
      have h2 : (start.val + d2) % (n + 1) = n := by
        simpa [Chain.offset] using (congrArg Fin.val heq2).symm
      have hlt_s := start.isLt
      have hmod_ge (x : ℕ) (hx1 : n + 1 ≤ x) (hx2 : x < 2 * (n + 1)) :
          x % (n + 1) = x - (n + 1) := by
        conv_lhs => rw [show x = (x - (n + 1)) + (n + 1) by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hc1 : start.val + d1 < n + 1 <;> by_cases hc2 : start.val + d2 < n + 1
      · rw [Nat.mod_eq_of_lt hc1] at h1
        rw [Nat.mod_eq_of_lt hc2] at h2
        omega
      · rw [Nat.mod_eq_of_lt hc1] at h1
        rw [hmod_ge _ (by omega) (by omega)] at h2
        omega
      · rw [hmod_ge _ (by omega) (by omega)] at h1
        rw [Nat.mod_eq_of_lt hc2] at h2
        omega
      · rw [hmod_ge _ (by omega) (by omega)] at h1
        rw [hmod_ge _ (by omega) (by omega)] at h2
        omega
  intro hmem
  have hzero : wr.coeff (openCharge g z (n + 1) (2 * m)) = 0 :=
    PauliWord.coeff_eq_zero_of_not_within hmem wr hnot_within
  rw [coeff_openCharge_eq_sweepLog g z (by omega) wr hlast_r,
    coeff_sweepLog_eq_base g z (2 * m) (by omega) wb hlast_b,
    coeff_sweepLog_top g z (2 * m) wb hfirst_b hlast_b,
    ite_eq_left (even_two_mul m)] at hzero
  exact mul_ne_zero two_ne_zero (frontWord_leftNest_ne_zero g z plus minus (2 * m) false) hzero

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin
