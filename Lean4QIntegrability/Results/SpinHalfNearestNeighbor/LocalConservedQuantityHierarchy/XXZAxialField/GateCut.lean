module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.TransferField

/-! A row cut at a regular vertex is an ordered product of neighboring physical gates. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux)
local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "ssnoc" => Fin.snoc (α := fun _ => Spin)

abbrev PhysicalGate := Op Spin (Fin 2)

/-- The physical output order is auxiliary, physical; the input order is reversed. -/
def checkedGate (V : PhysicalGate) : PhysicalGate := fun s t => V s ![t 1, t 0]

/-- Endpoints j and j+1 of an interior bond of a cut ring. -/
def cutBond {n : ℕ} (j : Fin n) : Fin 2 ↪ Fin (n + 1) where
  toFun := ![j.castSucc, j.succ]
  inj' a b eq := by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]

/-- From left to right, the checked gates occupy bonds (0,1), (1,2), ... . -/
noncomputable def cutGateProduct {n : ℕ} (V : Fin n → PhysicalGate) : Op Spin (Fin (n + 1)) :=
  (List.ofFn fun j => Op.embed (cutBond j) (checkedGate (V j))).prod

/-- Auxiliary matrix of a two-site vertex at fixed physical input and output spins. -/
def gateSlice (V : PhysicalGate) (s t : Spin) : Aux := fun a b => V ![a,s] ![b,t]

/-- Auxiliary row with a separate physical two-site matrix at each position. -/
noncomputable def gateRow {n : ℕ} (V : Fin n → PhysicalGate) (s t : Fin n → Spin) : Aux :=
  (List.ofFn fun j => gateSlice (V j) (s j) (t j)).prod

private theorem gateRow_succ {n : ℕ} (V : Fin (n + 1) → PhysicalGate) (s t : Fin (n + 1) → Spin) :
    gateRow V s t = gateSlice (V 0) (s 0) (t 0) *
      gateRow (Fin.tail V) (Fin.tail s) (Fin.tail t) := by
  rw [gateRow, List.ofFn_succ, List.prod_cons]
  rfl

private theorem embed_prod {n : ℕ} (e : Fin n ↪ Fin (n + 1)) (l : List (Op Spin (Fin n))) :
    Op.embed e l.prod = (l.map (Op.embed e)).prod := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.prod_cons, List.map_cons, Op.embed_mul, ih]

private theorem cutGateProduct_succ {n : ℕ} (V : Fin (n + 1) → PhysicalGate) :
    cutGateProduct V = Op.embed (cutBond (0 : Fin (n + 1))) (checkedGate (V 0)) *
      Op.embed (Fin.succEmb _) (cutGateProduct (Fin.tail V)) := by
  rw [cutGateProduct, List.ofFn_succ, List.prod_cons, cutGateProduct, embed_prod, List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, Op.embed_embed]
  congr 1
  apply Function.Embedding.ext
  intro x
  fin_cases x <;> rfl

private theorem tail_embed {n : ℕ} (M : Op Spin (Fin n)) (a b : Spin) (s t : Fin n → Spin) :
    Op.embed (Fin.succEmb _) M (scons a s) (scons b t) = if a = b then M s t else 0 := by
  rw [Op.embed_apply]
  have off : (∀ i, (∀ j, Fin.succEmb _ j ≠ i) → scons a s i = scons b t i) ↔ a = b := by
    constructor
    · intro h
      exact h 0 (fun j => j.succ_ne_zero)
    · rintro rfl i
      exact Fin.cases (fun _ => rfl) (fun j h => (h j rfl).elim) i
  simp only [off]
  rfl

private theorem first_embed {n : ℕ} (M : PhysicalGate) (a b c d : Spin) (s t : Fin n → Spin) :
    Op.embed (cutBond (0 : Fin (n + 1))) M (scons a (scons b s)) (scons c (scons d t)) =
      if s = t then M ![a,b] ![c,d] else 0 := by
  let e := cutBond (0 : Fin (n + 1))
  have sub (x y : Spin) (v : Fin n → Spin) : scons x (scons y v) ∘ e = ![x,y] := by
    funext j
    fin_cases j <;> rfl
  change Op.embed e M _ _ = _
  rw [Op.embed_apply, sub, sub]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    apply h j.succ.succ
    intro x
    fin_cases x <;> simp [e, cutBond, Fin.ext_iff]
  · rintro rfl i
    refine Fin.cases (fun h => (h 0 rfl).elim) (fun j => ?_) i
    exact Fin.cases (fun h => (h 1 rfl).elim) (fun _ _ => rfl) j

private theorem first_mul_tail {n : ℕ} (V : PhysicalGate) (M : Op Spin (Fin (n + 1)))
    (a b c : Spin) (s : Fin n → Spin) (t : Fin (n + 1) → Spin) :
    (Op.embed (cutBond (0 : Fin (n + 1))) (checkedGate V) * Op.embed (Fin.succEmb _) M)
      (scons a (scons b s)) (scons c t) = ∑ x : Spin, V ![a,b] ![x,c] * M (scons x s) t := by
  rw [Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (n + 2) => Spin)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, tail_embed, mul_ite, mul_zero]
  rw [Finset.sum_eq_single c]
  · simp only [ite_true]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Spin)).sum_comp]
    simp [Fintype.sum_prod_type, Fin.consEquiv_apply, first_embed, checkedGate, ite_mul]
  · intro j _ ne
    simp [ne]
  · simp

/-- Reading the left auxiliary spin before the outputs and the right auxiliary spin
after the inputs turns the full open row into the ordered physical gate product. -/
theorem gateRow_eq_product {n : ℕ} (V : Fin n → PhysicalGate) (s t : Fin n → Spin) (a b : Spin) :
    gateRow V s t a b = cutGateProduct V (scons a s) (ssnoc t b) := by
  induction n generalizing a with
  | zero =>
    have eq : scons a s = ssnoc t b ↔ a = b := by
      constructor
      · intro same
        exact congrFun same 0
      · rintro rfl
        funext i
        fin_cases i
        rfl
    simp [gateRow, cutGateProduct, eq, Matrix.one_apply]
  | succ n ih =>
    rw [gateRow_succ, Matrix.mul_apply, cutGateProduct_succ]
    have outs : scons a s = scons a (scons (s 0) (Fin.tail s)) := by rw [Fin.cons_self_tail]
    have ins : ssnoc t b = scons (t 0) (ssnoc (Fin.tail t) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [outs, ins, first_mul_tail]
    apply Finset.sum_congr rfl
    intro x _
    rw [ih]
    rfl

/-- Taking the auxiliary trace closes an arbitrary ordered row into a periodic transfer. -/
noncomputable def gateTransfer {n : ℕ} (V : Fin n → PhysicalGate) : Op Spin (Fin n) :=
  fun s t => Matrix.trace (gateRow V s t)

theorem checkedGate_eq_mul_swap (V : PhysicalGate) : checkedGate V = V * XXX.swap 0 1 := by
  ext s t
  unfold XXX.swap XXX.sitePermutation Equiv.Perm.permMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv]
  change V s ![t 1, t 0] = V s (t ∘ (Equiv.swap 0 1).symm)
  congr 1
  funext j
  fin_cases j <;> simp

private theorem swap_slice (s t a b : Spin) :
    gateSlice (XXX.swap 0 1) s t a b = if a = t ∧ s = b then 1 else 0 := by
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;>
    simp [gateSlice, XXX.swap_apply, funext_iff, Fin.forall_fin_succ, Function.comp_def,
      Equiv.swap_apply_def]

private theorem cut_entry {n : ℕ} (V : Fin n → PhysicalGate) (s t : Fin (n + 1) → Spin) :
    gateTransfer (Fin.cons (XXX.swap 0 1) V) s t = cutGateProduct V s (t ∘ finRotate _) := by
  simp only [gateTransfer, Matrix.trace, Matrix.diag, gateRow_succ, Fin.cons_zero, Fin.tail_cons,
    Matrix.mul_apply, swap_slice, ite_and, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.ite_sum_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), gateRow_eq_product, Fin.cons_self_tail,
    Fin.snoc_eq_cons_rotate]
  simp only [Fin.cons_self_tail]
  rfl

/-- At the regular cut, right multiplication by the inverse cyclic shift leaves
precisely the checked neighboring gates, in the order of increasing physical site. -/
theorem gateTransfer_cut {n : ℕ} (V : Fin n → PhysicalGate) :
    gateTransfer (Fin.cons (XXX.swap 0 1) V) * XXX.sitePermutation (finRotate (n + 1)) =
      cutGateProduct V := by
  ext s t
  unfold XXX.sitePermutation Equiv.Perm.permMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv]
  change gateTransfer _ s (t ∘ (finRotate _).symm) = _
  rw [cut_entry, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

private theorem gateTransfer_head_smul {n : ℕ} (V : Fin n → PhysicalGate) (c : ℂ) :
    gateTransfer (Fin.cons (c • XXX.swap 0 1) V) = c • gateTransfer (Fin.cons (XXX.swap 0 1) V) := by
  ext s t
  have slice : gateSlice (c • XXX.swap 0 1) (s 0) (t 0) = c • gateSlice (XXX.swap 0 1) (s 0) (t 0) := rfl
  simp only [gateTransfer, gateRow_succ, Fin.cons_zero, Fin.tail_cons, slice, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.smul_apply]

/-- At constant spectral parameter the general row recovers the actual six-vertex transfer. -/
theorem gateTransfer_uniform (q z : ℂ) (n : ℕ) :
    gateTransfer (fun _ : Fin n => rMatrix (0 : Fin 2) 1 q z) = transfer q n z := by
  have rows (s t : Fin n → Spin) :
      gateRow (fun _ : Fin n => rMatrix (0 : Fin 2) 1 q z) s t = rowMonodromy q z n s t := by
    induction n with
    | zero => simp [gateRow, rowMonodromy]
    | succ n ih =>
      rw [gateRow_succ, rowMonodromy, show Fin.tail (fun _ : Fin (n + 1) => rMatrix (0 : Fin 2) 1 q z) =
        (fun _ => rMatrix (0 : Fin 2) 1 q z) from rfl, ih]
      congr 1
      ext a b
      exact (vertex_eq_rMatrix _ _ _ _ _ _).symm
  ext s t
  exact congrArg Matrix.trace (rows s t)

/-- The regular six-vertex weight at the cut contributes one factor q²−1; all
other sites may have arbitrary independent complex spectral parameters. -/
theorem sixVertex_regular_cut {n : ℕ} (q : ℂ) (z : Fin (n + 1) → ℂ) (regularSite : z 0 = 1) :
    gateTransfer (fun i => rMatrix (0 : Fin 2) 1 q (z i)) * XXX.sitePermutation (finRotate (n + 1)) =
      (q ^ 2 - 1) • cutGateProduct (fun i => rMatrix (0 : Fin 2) 1 q (z i.succ)) := by
  let V (i : Fin n) := rMatrix (0 : Fin 2) 1 q (z i.succ)
  have cut : (fun i => rMatrix (0 : Fin 2) 1 q (z i)) = Fin.cons ((q ^ 2 - 1) • XXX.swap 0 1) V := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [regularSite, regular]
  rw [cut, gateTransfer_head_smul, Matrix.smul_mul, gateTransfer_cut]


theorem tail_embed_apply {n : ℕ} (M : Op Spin (Fin n)) (a b : Spin) (s t : Fin n → Spin) :
    Op.embed (Fin.succEmb _) M (scons a s) (scons b t) = if a = b then M s t else 0 := tail_embed M a b s t

theorem first_mul_tail_apply {n : ℕ} (V : PhysicalGate) (M : Op Spin (Fin (n + 1)))
    (a b c : Spin) (s : Fin n → Spin) (t : Fin (n + 1) → Spin) :
    (Op.embed (cutBond (0 : Fin (n + 1))) (checkedGate V) * Op.embed (Fin.succEmb _) M)
      (scons a (scons b s)) (scons c t) = ∑ x : Spin, V ![a,b] ![x,c] * M (scons x s) t := first_mul_tail V M a b c s t

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
