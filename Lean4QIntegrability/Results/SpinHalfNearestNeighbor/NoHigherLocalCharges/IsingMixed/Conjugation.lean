module

public import Lean4QIntegrability.Knowledge.Pauli.Locality

/-! Conjugation of chain operators by one invertible single-site matrix placed at every
site. It preserves each range space and all commutation relations, so a global change of the
on-site basis moves local conserved quantities to local conserved quantities of the same
range. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

theorem tensor_one {ι : Type*} [Fintype ι] :
    Op.tensor (fun _ : ι => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext s t
  simp [Matrix.one_apply, Fintype.prod_boole, funext_iff]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {S S' : Matrix (Fin 2) (Fin 2) ℂ}

/-- The operator `S ⊗ ⋯ ⊗ S · Q · S' ⊗ ⋯ ⊗ S'`. It is a similarity when `S * S' = 1`. -/
def conj (S S' : Matrix (Fin 2) (Fin 2) ℂ) (Q : Op (Fin 2) ι) : Op (Fin 2) ι :=
  Op.tensor (fun _ => S) * Q * Op.tensor (fun _ => S')

theorem uniform_mul (h : S * S' = 1) :
    Op.tensor (fun _ : ι => S) * Op.tensor (fun _ : ι => S') = 1 := by
  rw [Op.tensor_mul, h, tensor_one]

@[simp] theorem conj_zero : conj S S' (0 : Op (Fin 2) ι) = 0 := by simp [conj]

theorem conj_add (P Q : Op (Fin 2) ι) : conj S S' (P + Q) = conj S S' P + conj S S' Q := by
  simp [conj, mul_add, add_mul]

theorem conj_smul (c : ℂ) (Q : Op (Fin 2) ι) : conj S S' (c • Q) = c • conj S S' Q := by
  simp [conj]

theorem conj_sum {α : Type*} (s : Finset α) (f : α → Op (Fin 2) ι) :
    conj S S' (∑ x ∈ s, f x) = ∑ x ∈ s, conj S S' (f x) := by
  simp [conj, Finset.mul_sum, Finset.sum_mul]

theorem conj_one (h : S * S' = 1) : conj S S' (1 : Op (Fin 2) ι) = 1 := by
  rw [conj, mul_one, uniform_mul h]

theorem conj_mul (h : S * S' = 1) (P Q : Op (Fin 2) ι) :
    conj S S' (P * Q) = conj S S' P * conj S S' Q := by
  have back : Op.tensor (fun _ : ι => S') * Op.tensor (fun _ : ι => S) = 1 :=
    uniform_mul (mul_eq_one_comm.mp h)
  simp only [conj, mul_assoc]
  rw [← mul_assoc (Op.tensor fun _ => S') (Op.tensor fun _ => S), back, one_mul]

/-- Conjugating back with the two matrices exchanged undoes the conjugation. -/
theorem conj_conj (h : S * S' = 1) (Q : Op (Fin 2) ι) : conj S' S (conj S S' Q) = Q := by
  have back : Op.tensor (fun _ : ι => S') * Op.tensor (fun _ : ι => S) = 1 :=
    uniform_mul (mul_eq_one_comm.mp h)
  simp only [conj, mul_assoc]
  rw [back, mul_one, ← mul_assoc, back, one_mul]

theorem commute_conj (h : S * S' = 1) {P Q : Op (Fin 2) ι} (comm : Commute P Q) :
    Commute (conj S S' P) (conj S S' Q) := by
  rw [Commute, SemiconjBy, ← conj_mul h, ← conj_mul h, comm.eq]

theorem conj_tensor (w : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    conj S S' (Op.tensor w) = Op.tensor fun i => S * w i * S' := by
  rw [conj, Op.tensor_mul, Op.tensor_mul]

theorem conj_site (h : S * S' = 1) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : ι) :
    conj S S' (Op.site A i) = Op.site (S * A * S') i := by
  rw [Op.site, conj_tensor, Op.site]
  congr 1
  funext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [Function.update_of_ne hl, h]

/-- Embedding a tensor product extends it by identities at the sites outside the block. -/
theorem embed_tensor (e : κ ↪ ι) (w : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    Op.embed e (Op.tensor w) = Op.tensor (Function.extend e w fun _ => 1) := by
  classical
  ext s t
  simp only [Op.embed_apply, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi, agrees i (fun a h => hi ⟨a, h⟩)]
      exact Matrix.one_apply_eq _
    · intro a
      rw [e.injective.extend_apply]
  · push Not at agrees
    obtain ⟨i, off, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Function.extend_apply' _ _ _ (fun ⟨a, h⟩ => off a h)]
    exact Matrix.one_apply_ne different

/-- The similarity acts inside an embedded block as it acts on the block itself. -/
theorem conj_embed (h : S * S' = 1) {m N : ℕ} (e : Fin m ↪ Fin N) (A : Op (Fin 2) (Fin m)) :
    conj S S' (Op.embed e A) = Op.embed e (conj S S' A) := by
  have mem : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m)) := by
    rw [PauliWord.span_all]
    trivial
  induction mem using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨v, rfl⟩ := hA
    change conj S S' (Op.embed e (Op.tensor _)) = Op.embed e (conj S S' (Op.tensor _))
    rw [embed_tensor, conj_tensor, conj_tensor, embed_tensor]
    congr 1
    funext i
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [e.injective.extend_apply, e.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi, mul_one, h]
  | zero => simp
  | add A B _ _ ha hb => rw [Op.embed_add, conj_add, ha, hb, conj_add, Op.embed_add]
  | smul a A _ ha => rw [Op.embed_smul, conj_smul, ha, conj_smul, Op.embed_smul]

/-- A global on-site similarity preserves every range space. -/
theorem conj_mem_rangeLE (h : S * S' = 1) {b : Boundary} {N k : ℕ} {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) b N k) : conj S S' Q ∈ Chain.rangeLE (Fin 2) b N k := by
  induction hQ using Submodule.span_induction with
  | mem A hA =>
    rcases hA with hA | ⟨m, hm, hk, j, hj, A, rfl⟩
    · obtain rfl : A = 1 := hA
      rw [conj_one h]
      exact Chain.one_mem_rangeLE
    · rw [conj_embed h]
      exact Chain.embed_shift_mem_rangeLE hm hk hj _
  | zero => simp
  | add A B _ _ ha hb => exact conj_add A B ▸ Submodule.add_mem _ ha hb
  | smul a A _ ha => exact conj_smul a A ▸ Submodule.smul_mem _ a ha

/-- A local conserved quantity stays one, at the same range, in the new on-site basis. -/
theorem isLocalCharge_conj (h : S * S' = 1) {b : Boundary} {N k : ℕ} {H Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge b k H Q) :
    Chain.IsLocalCharge b k (conj S S' H) (conj S S' Q) :=
  ⟨conj_mem_rangeLE h hQ.1, commute_conj h hQ.2⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
