module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Regularity
public import Lean4QIntegrability.Core.Lattice.Chain
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RowProduct
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A single arbitrary two-spin vertex in the regular row acts on the oriented
physical bond from its predecessor to the marked site. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux)

local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "ssnoc" => Fin.snoc (α := fun _ => Spin)

/-- Trace of the regular swap row with the vertex at `i` replaced by `K`.
The two indices of each product state of `K` are ordered auxiliary, physical. -/
noncomputable def markedTrace {N : ℕ} (i : Fin N) (K : Op Spin (Fin 2)) : Op Spin (Fin N) :=
  fun s t => Matrix.trace ((List.ofFn fun j => if i = j then (fun a b => K ![a, s j] ![b, t j] : Aux)
    else XXX.vertex 0 (s j) (t j) : List Aux).prod)

private theorem product_regular (N : ℕ) (s t : Fin N → Spin) :
    (List.ofFn fun j => XXX.vertex 0 (s j) (t j)).prod = XXX.rowMonodromy 0 N s t := by
  induction N with
  | zero => simp [XXX.rowMonodromy]
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, XXX.rowMonodromy, ← ih]
    rfl

/-- Entries of a two-site density after its input legs have been exchanged. -/
private noncomputable def bondEntry {N : ℕ} (p i : Fin N) (K : Op Spin (Fin 2))
    (s t : Fin N → Spin) : ℂ :=
  if ∀ j, j ≠ p → j ≠ i → s j = t j then K ![s p, s i] ![t i, t p] else 0

private theorem marked_zero {n : ℕ} (K : Op Spin (Fin 2)) (s t : Fin (n + 2) → Spin) :
    markedTrace 0 K s (t ∘ (finRotate _).symm) = bondEntry (Fin.last (n + 1)) 0 K s t := by
  have ends (x : Fin (n + 2) → Spin) : ∃ (h : Spin) (m : Fin n → Spin) (l : Spin),
      x = scons h (ssnoc m l) :=
    ⟨_, _, _, by rw [Fin.snoc_init_self, Fin.cons_self_tail]⟩
  obtain ⟨h, m, l, rfl⟩ := ends s
  obtain ⟨h', m', l', rfl⟩ := ends t
  have rotate : scons h' (ssnoc m' l') ∘ (finRotate _).symm = scons l' (scons h' m') := by
    funext j
    rw [Function.comp_apply, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_eq_cons_rotate]
    simp only [Equiv.apply_symm_apply]
  have off : (∀ j : Fin (n + 2), j ≠ Fin.last (n + 1) → j ≠ 0 →
      scons h (ssnoc m l) j = scons h' (ssnoc m' l') j) ↔ m = m' := by
    constructor
    · intro agree
      funext j
      have ne : j.castSucc.succ ≠ Fin.last (n + 1) := by
        intro same
        have := congrArg Fin.val same
        simp at this
        omega
      simpa using agree j.castSucc.succ ne (Fin.succ_ne_zero _)
    · rintro rfl j
      refine Fin.cases (by simp) (fun k => Fin.lastCases (by simp) (fun a => ?_) k) j
      simp
  rw [rotate, markedTrace, List.ofFn_succ, List.prod_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, Ne.symm (Fin.succ_ne_zero _), ↓reduceIte]
  rw [product_regular]
  simp only [bondEntry, off, Fin.cons_last, Fin.snoc_last, Fin.cons_zero]
  change (∑ a, ∑ b, K ![a, h] ![b, l'] *
    XXX.rowMonodromy 0 (n + 1) (ssnoc m l) (scons h' m') b a) = _
  simp only [XXX.rowMonodromy_zero_apply, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_inj, Fin.cons_inj]
  by_cases same : m = m'
  · fin_cases l <;> fin_cases h' <;> simp [same, mul_ite]
  · simp [same]

private theorem bondEntry_embed {N : ℕ} (hN : 2 ≤ N) (p : Fin N) (K : Op Spin (Fin 2))
    (s t : Fin N → Spin) :
    bondEntry p (finRotate _ p) K s t =
      Op.embed (Chain.shift p hN) (K * XXX.swap 0 1) s t := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let e := Chain.shift p hN
  have first : e 0 = p := by
    apply Fin.ext
    simp [e, Chain.offset, Nat.mod_eq_of_lt p.isLt]
  have second : e 1 = finRotate _ p := by
    apply Fin.ext
    simp [e, Chain.offset, Fin.add_def]
  have pair (x : Fin (n + 2) → Spin) : x ∘ e = ![x p, x (finRotate _ p)] := by
    funext j
    fin_cases j
    · exact congrArg x first
    · exact congrArg x second
  have off : (∀ j, (∀ a, e a ≠ j) → s j = t j) ↔
      ∀ j, j ≠ p → j ≠ finRotate _ p → s j = t j := by
    simp only [Fin.forall_fin_two, first, second]
    grind
  have mulSwap (u v : Fin 2 → Spin) :
      (K * XXX.swap 0 1 : Op Spin (Fin 2)) u v = K u (v ∘ Equiv.swap 0 1) := by
    have test (w : Fin 2 → Spin) : w ∘ Equiv.swap 0 1 = v ↔ w = v ∘ Equiv.swap 0 1 := by
      constructor <;> rintro rfl <;> funext a <;> simp [Function.comp_def]
    simp [Matrix.mul_apply, XXX.swap_apply, test, mul_ite]
  change _ = Op.embed e _ s t
  have legs : ![t p, t (finRotate _ p)] ∘ Equiv.swap 0 1 = ![t (finRotate _ p), t p] := by
    funext j
    fin_cases j <;> rfl
  simp only [Op.embed_apply, off, mulSwap, pair, legs, bondEntry]

private theorem bondEntry_rotate {N : ℕ} (r : Equiv.Perm (Fin N)) (p i : Fin N)
    (K : Op Spin (Fin 2)) (s t : Fin N → Spin) :
    bondEntry p i K (s ∘ r) (t ∘ r) = bondEntry (r p) (r i) K s t := by
  have off : (∀ j, j ≠ p → j ≠ i → s (r j) = t (r j)) ↔
      ∀ j, j ≠ r p → j ≠ r i → s j = t j := by
    constructor
    · intro h j
      obtain ⟨k, rfl⟩ := r.surjective j
      simpa only [ne_eq, r.injective.eq_iff] using h k
    · intro h k
      simpa only [ne_eq, r.injective.eq_iff] using h (r k)
  simp only [bondEntry, Function.comp_apply, off]

private theorem marked_rotate {n : ℕ} (i : Fin (n + 1)) (K : Op Spin (Fin 2))
    (s t : Fin (n + 1) → Spin) :
    markedTrace i K (s ∘ finRotate _) (t ∘ finRotate _) =
      markedTrace (finRotate _ i) K s t := by
  let r := finRotate (n + 1)
  let F (j : Fin (n + 1)) : Aux := if r i = j then (fun a b => K ![a, s j] ![b, t j])
    else XXX.vertex 0 (s j) (t j)
  have cut := trace_product_rotate F 1
  rw [pow_one] at cut
  change _ = (List.ofFn F).prod.trace
  rw [← cut]
  simp only [markedTrace, Function.comp_def, F, ← show r = finRotate _ from rfl, r.injective.eq_iff]

private theorem marked_normalized {n : ℕ} (i : Fin (n + 2)) (K : Op Spin (Fin 2))
    (s t : Fin (n + 2) → Spin) :
    markedTrace i K s (t ∘ (finRotate _).symm) = bondEntry ((finRotate _).symm i) i K s t := by
  let r := finRotate (n + 2)
  change markedTrace i K s (t ∘ r.symm) = bondEntry (r.symm i) i K s t
  induction i using Fin.induction generalizing s t with
  | zero =>
    have prev : r.symm 0 = Fin.last _ := r.symm_apply_eq.mpr finRotate_last.symm
    rw [prev]
    exact marked_zero K s t
  | succ k ih =>
    have step : r k.castSucc = k.succ := finRotate_of_lt k.isLt
    rw [← step, ← marked_rotate]
    have eq : (t ∘ r.symm) ∘ r = (t ∘ r) ∘ r.symm := by
      simp only [Function.comp_assoc, Equiv.symm_comp_self, Equiv.self_comp_symm]
    change markedTrace k.castSucc K (s ∘ r) ((t ∘ r.symm) ∘ r) = _
    rw [eq, ih, bondEntry_rotate, r.apply_symm_apply, r.symm_apply_apply]

/-- At the regular point a marked vertex is the physical density `K P` on the
oriented preceding bond, followed by the regular one-site translation. -/
theorem markedTrace_eq {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (K : Op Spin (Fin 2)) :
    markedTrace i K = Op.embed (Chain.shift ((finRotate N).symm i) hN) (K * XXX.swap 0 1) *
      XXX.transfer N 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let r := finRotate (n + 2)
  let A := Op.embed (Chain.shift (r.symm i) hN) (K * XXX.swap 0 1)
  ext s u
  let t := u ∘ r
  have col : u = t ∘ r.symm := by simp [t, Function.comp_assoc]
  rw [col, marked_normalized, XXX.transfer_zero _ (by omega)]
  change bondEntry (r.symm i) i K s t = (A * XXX.sitePermutation r.symm : Op Spin (Fin (n + 2))) s (t ∘ r.symm)
  have entry := bondEntry_embed hN (r.symm i) K s t
  change bondEntry (r.symm i) (r (r.symm i)) K s t = A s t at entry
  rw [r.apply_symm_apply] at entry
  rw [entry]
  change A s t = _
  have cond (v : Fin (n + 2) → Spin) : v ∘ r.symm = t ∘ r.symm ↔ v = t :=
    ⟨fun h => funext fun j => by simpa only [Function.comp_apply, r.symm_apply_apply] using congrFun h (r j),
      fun h => h ▸ rfl⟩
  simp [Matrix.mul_apply, XXX.sitePermutation, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.arrowCongr, cond, mul_ite]


end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
