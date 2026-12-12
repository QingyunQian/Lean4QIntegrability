module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Hamiltonian
public import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.NoncommRing

/-! Propagation of a marked bond through a regular ordered gate row. Moving
the left endpoint by one site costs one power of the spectral variable. The
first coefficient to reach that endpoint is an iterated commutator. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open PowerSeries Matrix
noncomputable section

abbrev OpSeries (n : ℕ) := PowerSeries (Op Spin (Fin n))

def embedRing {m n : ℕ} (e : Fin m ↪ Fin n) : Op Spin (Fin m) →+* Op Spin (Fin n) where
  toFun := Op.embed e
  map_zero' := Op.embed_zero e
  map_one' := Op.embed_one e
  map_add' := Op.embed_add e
  map_mul' := Op.embed_mul e

def place {m n : ℕ} (e : Fin m ↪ Fin n) : OpSeries m →+* OpSeries n :=
  PowerSeries.map (embedRing e)

abbrev tail {n : ℕ} : OpSeries n →+* OpSeries (n+1) := place (Fin.succEmb n)

abbrev first (n : ℕ) : OpSeries 2 →+* OpSeries (n+2) := place (XXZAxialField.cutBond (0 : Fin (n+1)))

@[simp] theorem coeff_place {m n : ℕ} (e : Fin m ↪ Fin n) (S : OpSeries m) (k : ℕ) :
    coeff k (place e S) = Op.embed e (coeff k S) := by
  exact coeff_map (embedRing e) k S

@[simp] theorem place_X {m n : ℕ} (e : Fin m ↪ Fin n) : place e X = X := map_X _

private theorem remote {n : ℕ} (G : OpSeries 2) (F : OpSeries n) :
    Commute (first n G) (tail (tail F)) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
    (f := fun p : ℕ × ℕ => coeff p.1 (tail (tail F)) * coeff p.2 (first n G))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [first, tail, coeff_place, Op.embed_embed]
  apply (XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _ _ _ _).eq
  intro i p eq
  fin_cases i <;> simp [XXZAxialField.cutBond, Fin.ext_iff] at eq

/-- Nonconstant part of a regularly normalized gate, shifted down by one
degree so its constant coefficient is the two-site Hamiltonian. -/
def gateTail (G : OpSeries 2) : OpSeries 2 := mk (fun k => coeff (k+1) G)

theorem split_gate (G : OpSeries 2) (regular : constantCoeff G = 1) :
    G = 1 + X * gateTail G := by
  simpa only [regular, map_one, add_comm, gateTail] using eq_X_mul_shift_add_const G

/-- The right logarithmic derivative at the rightmost gate, conjugated
through all gates lying strictly to its left. -/
def markedCurrent (G B D : OpSeries 2) : (n : ℕ) → OpSeries (n+2)
  | 0 => D
  | n+1 => first (n+1) G * tail (markedCurrent G B D n) * first (n+1) B

/-- Connected contribution reaching both endpoints of the marked interval
after removal of its compulsory powers of X. -/
def connected (L B D : OpSeries 2) : (n : ℕ) → OpSeries (n+2)
  | 0 => D
  | n+1 =>
      let S := tail (connected L B D n)
      (first (n+1) L * S - S * first (n+1) L) * first (n+1) B

private theorem conjugate_expansion {K : Type*} [Ring K] (G L B S : PowerSeries K)
    (norm : G = 1 + X * L) (inv : G * B = 1) :
    G * S * B = S + X * ((L * S - S * L) * B) := by
  calc G * S * B = S * (G * B) + (G * S - S * G) * B := by noncomm_ring
       _ = S + X * ((L * S - S * L) * B) := by
         rw [inv, mul_one, norm]
         rw [add_mul, mul_add, one_mul, mul_one, ← mul_assoc S X, (PowerSeries.commute_X S).eq]
         noncomm_ring

theorem markedCurrent_step (G B D : OpSeries 2) (regular : constantCoeff G = 1)
    (inv : G * B = 1) (n : ℕ) :
    markedCurrent G B D (n+1) = tail (markedCurrent G B D n) +
      X ^ (n+1) * connected (gateTail G) B D (n+1) := by
  let L := gateTail G
  have part (m : ℕ) : first m G = 1 + X * first m L := by
    conv_lhs => rw [split_gate G regular]
    rw [map_add, map_one, map_mul, place_X]
  have inverse (m : ℕ) : first m G * first m B = 1 := by rw [← map_mul, inv, map_one]
  induction n with
  | zero =>
    change first 1 G * tail D * first 1 B = tail D +
      X ^ 1 * ((first 1 L * tail D - tail D * first 1 L) * first 1 B)
    rw [pow_one]
    exact conjugate_expansion (first 1 G) (first 1 L) (first 1 B) (tail D) (part 1) (inverse 1)
  | succ n ih =>
    let M := markedCurrent G B D n
    let F := connected L B D (n+1)
    let i := n+2
    have sep : first i G * tail (tail M) * first i B = tail (tail M) := by
      rw [(remote G M).eq, mul_assoc, inverse, mul_one]
    have eq := conjugate_expansion _ _ _ (tail F) (part i) (inverse i)
    change first i G * tail (markedCurrent G B D (n+1)) * first i B =
      tail (markedCurrent G B D (n+1)) + X ^ (n+2) * _
    rw [ih, map_add, map_mul, map_pow, place_X, mul_add, add_mul, sep]
    change _ + first i G * (X ^ (n+1) * tail F) * first i B =
      _ + X ^ (n+1) * tail F + X ^ (n+2) * _
    rw [← mul_assoc (first i G), (PowerSeries.commute_X_pow (first i G) (n+1)).eq,
      mul_assoc (X ^ (n+1)), mul_assoc (X ^ (n+1)), eq, mul_add, ← mul_assoc (X ^ (n+1)) X,
      ← pow_succ, ← add_assoc (tail (tail M))]
    rfl

/-- The order-preserving embedding as a right-aligned interval. -/
def suffix {m n : ℕ} (size : m ≤ n) : Fin m ↪ Fin n where
  toFun i := ⟨i.val + (n-m), by have := i.isLt; omega⟩
  inj' _ _ eq := Fin.ext (by have := congrArg Fin.val eq; simpa using this)

theorem embed_suffix_refl {m : ℕ} (A : Op Spin (Fin m)) : Op.embed (suffix (le_refl m)) A = A := by
  have id (i : Fin m) : suffix (le_refl m) i = i := Fin.ext (by simp [suffix])
  ext s t
  simp [Op.embed_apply, id, Function.comp_def]

/-- At fixed order k, the logarithmic derivative on an open row acts only
on the last k+2 spins, independently of the length to its left. -/
theorem markedCurrent_local (G B D : OpSeries 2) (regular : constantCoeff G = 1)
    (inv : G * B = 1) {k n : ℕ} (room : k ≤ n) :
    coeff k (markedCurrent G B D n) = Op.embed (suffix (by omega : k+2 ≤ n+2))
      (coeff k (markedCurrent G B D k)) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact (embed_suffix_refl _).symm
  | succ n ih =>
    rcases room.eq_or_lt with same | lt
    · subst k
      exact (embed_suffix_refl _).symm
    · have h : k ≤ n := by omega
      rw [markedCurrent_step G B D regular inv, map_add, coeff_X_pow_mul', ite_eq_right (by omega),
        add_zero, coeff_place, ih h, Op.embed_embed]
      congr 1
      apply Function.Embedding.ext
      intro i
      apply Fin.ext
      change i.val + (n+2-(k+2)) + 1 = i.val + (n+1+2-(k+2))
      omega

/-- The top contribution has one extra commutator with the adjacent
Hamiltonian density at every step. -/
theorem connected_leading (L B D : OpSeries 2) (reg : constantCoeff B = 1) (n : ℕ) :
    constantCoeff (connected L B D (n+1)) =
      Op.embed (XXZAxialField.cutBond (0 : Fin (n+2))) (constantCoeff L) *
        Op.embed (Fin.succEmb _) (constantCoeff (connected L B D n)) -
      Op.embed (Fin.succEmb _) (constantCoeff (connected L B D n)) *
        Op.embed (XXZAxialField.cutBond (0 : Fin (n+2))) (constantCoeff L) := by
  have relocate {a b : ℕ} (e : Fin a ↪ Fin b) (S : OpSeries a) :
      constantCoeff (place e S) = Op.embed e (constantCoeff S) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_place, coeff_zero_eq_constantCoeff_apply]
  simp only [connected, first, tail, map_mul, map_sub, relocate, reg, Op.embed_one, mul_one]

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
