import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic
import Lean4QIntegrability.Knowledge.Pauli.Window

open Lean4QIntegrability Lean4QIntegrability.LocalConservedQuantityHierarchy

namespace ReviewChecks

def zeroFamily (b : Boundary) : ChainFamily b where
  dim := 2
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian _ _ := 0

def singletonFamily (b : Boundary) : ChainFamily b where
  dim := 2
  sizes := {1}
  positive N h := by have : N = 1 := h; omega
  hamiltonian _ _ := 0

def prefixWord (N k : ℕ) : PauliWord N := fun i =>
  if i.val < k then .Z else .I

theorem prefixRange {b : Boundary} {N k : ℕ} (hk : 0 < k) (hN : 2 * k ≤ N) :
    (prefixWord N k).matrix ∈ Chain.rangeLE (Fin 2) b N k ∧
    (prefixWord N k).matrix ∉ Chain.rangeLE (Fin 2) b N (k - 1) := by
  let j : Fin N := ⟨0, by omega⟩
  let w : PauliWord k := fun _ => .Z
  have fit : j.val + k ≤ N := by show 0 + k ≤ N; omega
  have shape : prefixWord N k = placed j w := by
    funext i
    rw [placed_on_interval j w fit]
    simp [prefixWord, j, w]
  constructor
  · have hm : k ≤ N := by omega
    let e := Chain.shift j hm
    have inside (a : Fin k) : placed j w (e a) = w a := placed_at j w hm a
    have outside (i : Fin N) (hi : i ∉ Set.range e) : placed j w i = .I :=
      placed_miss j w i (fun d hd => hi ⟨d, hd.symm⟩)
    rw [shape, ← PauliWord.embed_matrix e w (placed j w) inside outside]
    apply Chain.embed_shift_mem_rangeLE hm le_rfl
    cases b <;> simp [Boundary.starts, fit]
  · intro small
    rw [shape] at small
    have sharp : ¬ OpenWithin w (k - 1) := by
      intro within
      exact (lt_irrefl (k - 1)) (by
        simpa using within ⟨0, hk⟩ ⟨k - 1, by omega⟩ (by decide) (by decide))
    have vanishes := coeff_placed_zero small j w (by omega) sharp
    simp at vanishes

theorem prefixesCommute (N k l : ℕ) :
    Commute (prefixWord N k).matrix (prefixWord N l).matrix := by
  show _ * _ = _ * _
  rw [PauliWord.matrix_mul, PauliWord.matrix_mul]
  have phase (k l : ℕ) : (prefixWord N k).phase (prefixWord N l) = 1 := by
    unfold PauliWord.phase
    apply Finset.prod_eq_one
    intro i _
    unfold prefixWord
    split_ifs <;> rfl
  have combine : (prefixWord N k).combine (prefixWord N l) =
      (prefixWord N l).combine (prefixWord N k) := by
    funext i
    unfold PauliWord.combine prefixWord
    split_ifs <;> rfl
  rw [phase, phase, combine]

def prefixZFamily (b : Boundary) : ChainFamily b where
  dim := 2
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian N _ := (prefixWord N 1).matrix

def imaginaryFamily (b : Boundary) : ChainFamily b where
  dim := 2
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian _ _ := Complex.I • 1

theorem imaginaryRange (b : Boundary) : IsInteractionRange (imaginaryFamily b) 0 :=
  ⟨⟨0, fun _ _ _ => Submodule.smul_mem _ _ Chain.one_mem_rangeLE⟩, by omega⟩

theorem imaginaryNotHermitian (b : Boundary) :
    ¬ ((imaginaryFamily b).hamiltonian 1 (by decide : 0 < 1)).IsHermitian := by
  intro h
  let s : Fin 1 → Fin 2 := fun _ => 0
  have entry := congrArg (fun A : Op (Fin 2) (Fin 1) => (A s s).im)
    (show (Complex.I • (1 : Op (Fin 2) (Fin 1))).conjTranspose = Complex.I • 1 from h)
  norm_num [Matrix.conjTranspose_apply] at entry

end ReviewChecks
