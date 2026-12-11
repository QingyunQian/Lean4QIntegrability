module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.ExtensionQuotient
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact-range tables keep a matrix of endpoint coefficients for every site and
interior word. At the left boundary the block start moves by one site. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.EndpointTables

variable {α β S : Type*} [Fintype β]

abbrev Slice (β : Type*) := Matrix β β ℂ

abbrev Layer (S α β : Type*) (n : ℕ) := S → (Fin n → α) → Slice β

def vertical (K : α → Slice β) : Matrix (α × β) β ℂ := fun i j => K i.1 i.2 j

def horizontal (K : α → Slice β) : Matrix β (α × β) ℂ := fun i j => K j.1 i j.2

noncomputable def left (next : S ≃ S) (K : α → Slice β) (n : ℕ) :
    Layer S α β n →ₗ[ℂ] Layer S α β (n + 1) where
  toFun X s w := K (w 0) * X (next s) (Fin.tail w)
  map_add' X Y := by ext; simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [Matrix.mul_apply, mul_left_comm, Finset.mul_sum]

noncomputable def right (K : α → Slice β) (n : ℕ) :
    Layer S α β n →ₗ[ℂ] Layer S α β (n + 1) where
  toFun X s w := X s (Fin.init w) * K (w (Fin.last n))
  map_add' X Y := by ext; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [Matrix.mul_apply, mul_assoc, Finset.mul_sum]

theorem commute (next : S ≃ S) (L R : α → Slice β) (n : ℕ) (X : Layer S α β n) :
    right R (n + 1) (left next L n X) = left next L (n + 1) (right R n X) := by
  funext s w
  change L (w 0) * X (next s) (Fin.tail (Fin.init w)) * R (w (Fin.last (n + 1))) =
    L (w 0) * (X (next s) (Fin.init (Fin.tail w)) * R (w (Fin.last (n + 1))))
  rw [Fin.tail_init_eq_init_tail, Matrix.mul_assoc]

variable [Fintype α] [DecidableEq β]

private theorem factor_slices (L R X Y : α → Slice β)
    (li : ∃ U : Matrix β (α × β) ℂ, U * vertical L = 1)
    (ri : ∃ V : Matrix (α × β) β ℂ, horizontal R * V = 1)
    (eq : ∀ a b, X a * R b = L a * Y b) :
    ∃ Z : Slice β, (∀ a, X a = L a * Z) ∧ (∀ b, Y b = Z * R b) := by
  obtain ⟨U, hU⟩ := li
  obtain ⟨V, hV⟩ := ri
  have compatible : vertical X * horizontal R = vertical L * horizontal Y := by
    ext ⟨a,i⟩ ⟨b,j⟩
    exact congrArg (fun M : Slice β => M i j) (eq a b)
  let Z := horizontal Y * V
  have first : vertical X = vertical L * Z := by
    rw [show Z = horizontal Y * V from rfl, ← Matrix.mul_assoc, ← compatible,
      Matrix.mul_assoc, hV, Matrix.mul_one]
  have second : horizontal Y = Z * horizontal R := by
    calc
      horizontal Y = U * (vertical L * horizontal Y) := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = U * ((vertical L * Z) * horizontal R) := by rw [← compatible, ← first]
      _ = Z * horizontal R := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  exact ⟨Z, fun a => Matrix.ext fun i j => congrArg (fun M => M (a,i) j) first,
    fun b => Matrix.ext fun i j => congrArg (fun M => M i (b,j)) second⟩

omit [Fintype α] in
private theorem init_cons_snoc {n : ℕ} (a : α) (w : Fin n → α) (b : α) :
    Fin.init ((Fin.cons a (Fin.snoc w b : Fin (n + 1) → α) : Fin (n + 2) → α)) = Fin.cons a w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change (Fin.snoc w b : Fin (n + 1) → α) j.castSucc = w j
    rw [Fin.snoc_castSucc]

omit [Fintype α] in
private theorem last_cons_snoc {n : ℕ} (a : α) (w : Fin n → α) (b : α) :
    (Fin.cons a (Fin.snoc w b : Fin (n + 1) → α) : Fin (n + 2) → α) (Fin.last (n + 1)) = b := by
  change (Fin.snoc w b : Fin (n + 1) → α) (Fin.last n) = b
  rw [Fin.snoc_last]

/-- Solve the boundary equation separately at each block start and interior
word, then translate the common shorter table back to its block start. -/
theorem factor (next : S ≃ S) (L R : α → Slice β)
    (li : ∃ U : Matrix β (α × β) ℂ, U * vertical L = 1)
    (ri : ∃ V : Matrix (α × β) β ℂ, horizontal R * V = 1)
    (n : ℕ) (X Y : Layer S α β (n + 1))
    (eq : right R (n + 1) X = left next L (n + 1) Y) :
    ∃ Z : Layer S α β n, X = left next L n Z ∧ Y = right R n Z := by
  classical
  have per (s : S) (w : Fin n → α) :=
    factor_slices L R (fun a => X s (Fin.cons a w)) (fun b => Y (next s) (Fin.snoc w b)) li ri
      (fun a b => by
        have h := congrFun (congrFun eq s) ((Fin.cons a (Fin.snoc w b : Fin (n + 1) → α) : Fin (n + 2) → α))
        change X s (Fin.init ((Fin.cons a (Fin.snoc w b : Fin (n + 1) → α) : Fin (n + 2) → α))) * R ((Fin.cons a (Fin.snoc w b : Fin (n + 1) → α) : Fin (n + 2) → α) (Fin.last _)) =
          L a * Y (next s) (Fin.tail ((Fin.cons a (Fin.snoc w b : Fin (n + 1) → α) : Fin (n + 2) → α))) at h
        simpa only [init_cons_snoc, last_cons_snoc, Fin.tail_cons] using h)
  choose C hX hY using per
  refine ⟨fun s => C (next.symm s), ?_, ?_⟩
  · funext s w
    change X s w = L (w 0) * C (next.symm (next s)) (Fin.tail w)
    simpa only [Fin.cons_self_tail, Equiv.symm_apply_apply] using hX s (Fin.tail w) (w 0)
  · funext s w
    change Y s w = C (next.symm s) (Fin.init w) * R (w (Fin.last n))
    simpa only [Fin.snoc_init_self, Equiv.apply_symm_apply] using hY (next.symm s) (Fin.init w) (w (Fin.last n))

noncomputable def extensions (next : S ≃ S) (L R : α → Slice β)
    (li : ∃ U : Matrix β (α × β) ℂ, U * vertical L = 1)
    (ri : ∃ V : Matrix (α × β) β ℂ, horizontal R * V = 1) : Extensions (Layer S α β) where
  left := left next L
  right := right R
  commute := commute next L R
  factor := factor next L R li ri

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.EndpointTables
