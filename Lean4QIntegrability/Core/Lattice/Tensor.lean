module

public import Lean4QIntegrability.Core.Lattice.Operator
public import Mathlib.Algebra.Ring.Commute

namespace Lean4QIntegrability.Op

variable {B ι κ μ : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Embedding a tensor word places its factors on their images, with the
identity on the complement. -/
public theorem embed_tensor (e : κ ↪ ι) (w : κ → Matrix B B ℂ) :
    embed e (tensor w) = tensor (Function.extend e w fun _ => 1) := by
  classical
  apply Matrix.ext
  intro x y
  simp only [embed_apply, tensor_apply, Function.comp_apply]
  split
  · rename_i hoff
    apply Fintype.prod_of_injective e e.injective
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi, hoff i (fun a ha => hi ⟨a, ha⟩)]
      exact Matrix.one_apply_eq _
    · intro i
      rw [e.injective.extend_apply]
  · rename_i h
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Function.extend_apply' _ _ _ (show i ∉ Set.range e from fun ⟨a, ha⟩ => hi a ha)]
    simp [he]

/-- Two embedded words commute if the two factors at each shared site commute.
The test is vacuous for disjoint embeddings. -/
public theorem embed_tensor_commute [Fintype μ] [Fintype B] (e : κ ↪ ι) (f : μ ↪ ι)
    (w : κ → Matrix B B ℂ) (v : μ → Matrix B B ℂ)
    (h : ∀ a b, e a = f b → Commute (w a) (v b)) :
    Commute (embed e (tensor w)) (embed f (tensor v)) := by
  classical
  rw [Commute, SemiconjBy, embed_tensor, embed_tensor, tensor_mul, tensor_mul]
  congr 1
  funext i
  change Function.extend e w (fun _ => 1) i * Function.extend f v (fun _ => 1) i =
    Function.extend f v (fun _ => 1) i * Function.extend e w (fun _ => 1) i
  by_cases he : i ∈ Set.range e
  · by_cases hf : i ∈ Set.range f
    · obtain ⟨a, ha⟩ := he
      obtain ⟨b, hb⟩ := hf
      rw [← ha, e.injective.extend_apply, ha, ← hb, f.injective.extend_apply]
      exact (h a b (ha.trans hb.symm)).eq
    · rw [Function.extend_apply' _ _ _ hf, mul_one, one_mul]
  · rw [Function.extend_apply' _ _ _ he, one_mul, mul_one]

end Lean4QIntegrability.Op
