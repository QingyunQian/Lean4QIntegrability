module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor

private theorem sqrt_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

local macro "spin_entry" : tactic => `(tactic| (
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [generator, Spin.sz, Spin.sy, Spin.sx, Spin.lowering_apply, Spin.raising, Spin.Level,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, pow_two] <;>
    ring_nf <;> norm_num [sqrt_sq, Complex.I_sq] <;> ring))

theorem quadrupole_xx_yy : generator 3 = Spin.sx 2 ^ 2 - Spin.sy 2 ^ 2 := by spin_entry
theorem quadrupole_zz : generator 4 = (3 : ℂ) • Spin.sz 2 ^ 2 - (2 : ℂ) • (1 : Spin.Mat 2) := by spin_entry
theorem quadrupole_xy : generator 5 = Spin.sx 2 * Spin.sy 2 + Spin.sy 2 * Spin.sx 2 := by spin_entry

private theorem hermitian_sum {ι α : Type*} [Fintype ι] {A : ι → Matrix α α ℂ}
    (h : ∀ i, (A i).IsHermitian) : (∑ i, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

private theorem hermitian_real_smul {α : Type*} (r : ℝ) {A : Matrix α α ℂ}
    (h : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]

private theorem hermitian_anticommutator {A B : Spin.Mat 2}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B + B * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq, add_comm]

theorem generator_isHermitian (a : Fin 8) : (generator a).IsHermitian := by
  have hx : (Spin.sx 2).IsHermitian := by
    simp [Spin.sx, Spin.lowering, Matrix.IsHermitian, Matrix.conjTranspose_smul, add_comm]
  have hy : (Spin.sy 2).IsHermitian := by
    suffices (Complex.I / 2) • ((Spin.raising 2).conjTranspose - Spin.raising 2) =
        (-Complex.I / 2) • (Spin.raising 2 - (Spin.raising 2).conjTranspose) by
      simpa [Spin.sy, Spin.lowering, Matrix.IsHermitian, Matrix.conjTranspose_smul] using this
    rw [neg_div, neg_smul, ← smul_neg, neg_sub]
  have hz : (Spin.sz 2).IsHermitian := by
    simp [Spin.sz, Matrix.IsHermitian]
  fin_cases a
  · exact hx
  · exact hy
  · exact hz
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [generator, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [generator, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [generator, Matrix.conjTranspose_apply]
  · exact hermitian_anticommutator hy hz
  · exact hermitian_anticommutator hz hx

theorem bondDensity_isHermitian (p : Parameters) : (bondDensity p).IsHermitian := by
  refine hermitian_sum fun a => hermitian_sum fun b => hermitian_real_smul (p.K a b) ?_
  rw [Matrix.IsHermitian, Op.tensor_conjTranspose]
  congr 1
  funext i
  fin_cases i
  · exact (generator_isHermitian a).eq
  · exact (generator_isHermitian b).eq

private theorem potential_isHermitian (p : Parameters) : (potential p).IsHermitian :=
  hermitian_sum fun a => hermitian_real_smul _ (generator_isHermitian a)

theorem hamiltonian_isHermitian (bc : Boundary) (p : Parameters) (N : ℕ) :
    (hamiltonian bc p N).IsHermitian := by
  unfold hamiltonian
  apply Matrix.IsHermitian.add
  · split
    · exact Chain.translationSum_isHermitian _ _ (bondDensity_isHermitian p)
    · exact Matrix.isHermitian_zero
  · apply hermitian_sum
    intro j
    rw [Op.site, Matrix.IsHermitian, Op.tensor_conjTranspose]
    congr 1
    funext k
    by_cases h : k = j <;> simp [Function.update, h, (potential_isHermitian p).eq]

private theorem site_mem_range (bc : Boundary) {N : ℕ} (j : Fin N) (A : Spin.Mat 2) :
    Op.site A j ∈ Chain.rangeLE (Fin 3) bc N 2 := by
  let e := Chain.shift j (show 1 ≤ N from j.pos)
  have shifts (i : Fin 1) : e i = j := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Fin.ext (by simp [e, Chain.offset, Nat.mod_eq_of_lt j.isLt])
  have entry : Op.embed e (Op.tensor ![A]) = Op.site A j := by
    ext s t
    simp only [Op.embed_apply, Op.site, Op.tensor_apply]
    split_ifs with agrees
    · rw [Finset.prod_eq_single j]
      · simp [shifts]
      · intro i _ ne
        rw [Function.update_of_ne ne]
        have eq := agrees i fun a => by simpa [shifts] using ne.symm
        rw [eq, Matrix.one_apply_eq]
      · simp
    · push Not at agrees
      obtain ⟨i, off, different⟩ := agrees
      have ne : i ≠ j := by simpa [shifts] using (off 0).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_of_ne ne, Matrix.one_apply_ne different])]
  rw [← entry]
  have start : j ∈ bc.starts N 1 := by
    cases bc
    · exact Finset.mem_univ _
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  exact Chain.embed_shift_mem_rangeLE j.pos (by decide) start _

theorem hamiltonian_mem_rangeLE (bc : Boundary) (p : Parameters) (N : ℕ) :
    hamiltonian bc p N ∈ Chain.rangeLE (Fin 3) bc N 2 := by
  unfold hamiltonian
  apply Submodule.add_mem
  · split
    · exact Chain.translationSum_mem_rangeLE _ le_rfl _
    · exact Submodule.zero_mem _
  · exact Submodule.sum_mem _ fun j _ => site_mem_range bc j _

theorem periodic_range_two (p : Parameters) (N : ℕ) :
    hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 3) .periodic N 2 :=
  hamiltonian_mem_rangeLE .periodic p N

end Lean4QIntegrability.SpinOneNearestNeighbor
