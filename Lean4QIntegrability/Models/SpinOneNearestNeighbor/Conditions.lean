module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor

/-! ### Exchange symmetry -/

/-- Only the initial three dipole coordinates can have nonzero exchange. -/
def bilinear (p : Parameters) : Prop :=
  ∀ i j : Fin 8, 3 ≤ i.val ∨ 3 ≤ j.val → p.K i j = 0

def nonsymmetricExchange (p : Parameters) : Prop := p.K ≠ p.K.transpose

def symmetricMultipolar (p : Parameters) : Prop := p.K = p.K.transpose ∧ ¬bilinear p

def symmetricBilinear (p : Parameters) : Prop := p.K = p.K.transpose ∧ bilinear p

/-! ### Rotations of the coefficient indices about the fixed z axis -/

/-- The planes in catalog order are (1,2), (8,7) and (4,6).
The reversed order of the last two coordinates changes the signs in that block. -/
noncomputable def rotationBlocks (c s c₂ s₂ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![c, -s, 0, 0,  0, 0,   0,  0;
     s, c,  0, 0,  0, 0,   0,  0;
     0, 0,  1, 0,  0, 0,   0,  0;
     0, 0,  0, c₂, 0, -s₂, 0,  0;
     0, 0,  0, 0,  1, 0,   0,  0;
     0, 0,  0, s₂, 0, c₂,  0,  0;
     0, 0,  0, 0,  0, 0,   c,  s;
     0, 0,  0, 0,  0, 0,   -s, c]

noncomputable def zRotation (t : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  rotationBlocks (Real.cos t) (Real.sin t) (Real.cos (2 * t)) (Real.sin (2 * t))

/-- The first two planes turn by π and the third by 2π. -/
noncomputable def halfTurn : Matrix (Fin 8) (Fin 8) ℝ :=
  rotationBlocks (-1) 0 1 0

/-- The first two planes turn by 2π/3 and the third by 4π/3. -/
noncomputable def thirdTurn : Matrix (Fin 8) (Fin 8) ℝ :=
  rotationBlocks (-1 / 2) (Real.sqrt 3 / 2) (-1 / 2) (-Real.sqrt 3 / 2)

/-- Apply the same rotation to both indices of the bond and to the potential index. -/
def fixesCoefficients (p : Parameters) (R : Matrix (Fin 8) (Fin 8) ℝ) : Prop :=
  R * p.K * R.transpose = p.K ∧ R.mulVec p.v = p.v

def rotationFixes (p : Parameters) (t : ℝ) : Prop := fixesCoefficients p (zRotation t)

def u1 (p : Parameters) : Prop := ∀ t : ℝ, rotationFixes p t

def fixesAngleNotAll (p : Parameters) (R : Matrix (Fin 8) (Fin 8) ℝ) : Prop :=
  fixesCoefficients p R ∧ ∃ s : ℝ, ¬rotationFixes p s

def breaksBoth (p : Parameters) : Prop :=
  ¬fixesCoefficients p halfTurn ∧ ¬fixesCoefficients p thirdTurn

def symmetricBilinearU1 (p : Parameters) : Prop :=
  symmetricBilinear p ∧ u1 p

def symmetricBilinearZ2NotU1 (p : Parameters) : Prop :=
  symmetricBilinear p ∧ fixesAngleNotAll p halfTurn

def symmetricBilinearOther (p : Parameters) : Prop :=
  symmetricBilinear p ∧ breaksBoth p

def symmetricMultipolarU1 (p : Parameters) : Prop :=
  symmetricMultipolar p ∧ u1 p

def symmetricMultipolarZ2NotU1 (p : Parameters) : Prop :=
  symmetricMultipolar p ∧ fixesAngleNotAll p halfTurn

def symmetricMultipolarZ3NotU1 (p : Parameters) : Prop :=
  symmetricMultipolar p ∧ fixesAngleNotAll p thirdTurn

def symmetricMultipolarOther (p : Parameters) : Prop :=
  symmetricMultipolar p ∧ breaksBoth p

def nonsymmetricExchangeU1 (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ u1 p

def nonsymmetricExchangeZ2NotU1 (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ fixesAngleNotAll p halfTurn

def nonsymmetricExchangeZ3NotU1 (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ fixesAngleNotAll p thirdTurn

def nonsymmetricExchangeOther (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ breaksBoth p

/-! ### Bilinear–biquadratic exchange -/

/-- The single-ion anisotropy is the fifth potential coefficient (index 4). -/
def onlyV5 (p : Parameters) : Prop := ∀ i, i ≠ 4 → p.v i = 0

/-- Dipole coefficient x and quadrupole coefficient y, with T₅ normalized separately. -/
noncomputable def blbqExchange (x y : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal ![x, x, x, y, y / 3, y, y, y]

def blbqD (p : Parameters) : Prop :=
  ∃ x y, p.K = blbqExchange x y ∧ onlyV5 p

def blbq (p : Parameters) : Prop :=
  ∃ x y, p.K = blbqExchange x y ∧ p.v = 0

def blbqDNegative (p : Parameters) : Prop :=
  ∃ x y, p.K = blbqExchange x y ∧ onlyV5 p ∧ x ≠ y ∧
    (p.v 4 ≠ 0 ∨ (x ≠ -y ∧ x ≠ -3 * y))

def blbqNegative (p : Parameters) : Prop :=
  ∃ x y, p.K = blbqExchange x y ∧ p.v = 0 ∧ x ≠ -3 * y ∧ x ≠ -y ∧ x ≠ y

def heisenbergD (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange 1 0 ∧ onlyV5 p

def heisenberg (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange 1 0 ∧ p.v = 0

def akltD (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange 5 1 ∧ onlyV5 p

def aklt (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange 5 1 ∧ p.v = 0

def ulsD (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange 1 1 ∧ onlyV5 p

def uls (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange 1 1 ∧ p.v = 0

def tb (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange (-3) 1 ∧ p.v = 0

def tbDNonzero (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange (-3) 1 ∧ onlyV5 p ∧ p.v 4 ≠ 0

def pureBiquadratic (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange (-1) 1 ∧ p.v = 0

def pureBiquadraticDNonzero (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange (-1) 1 ∧ onlyV5 p ∧ p.v 4 ≠ 0

/-! ### Axial exchange -/

/-- Each ordered two-plane carries a block of the form [x y; -y x].
The two scalar coordinates are independent. -/
def axialTR (p : Parameters) : Prop :=
  (p.K 0 0, p.K 0 1) = (p.K 1 1, -p.K 1 0) ∧
  (p.K 7 7, p.K 7 6) = (p.K 6 6, -p.K 6 7) ∧
  (p.K 3 3, p.K 3 5) = (p.K 5 5, -p.K 5 3) ∧
  (∀ i j, i ≠ j → (i, j) ≠ (0, 1) → (i, j) ≠ (1, 0) →
    (i, j) ≠ (7, 6) → (i, j) ≠ (6, 7) → (i, j) ≠ (3, 5) → (i, j) ≠ (5, 3) →
    p.K i j = 0) ∧ onlyV5 p

noncomputable def axialExchange (a b c d e : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal ![b, b, a, e / 2, c, e / 2, d, d]

def axialReal (p : Parameters) : Prop :=
  ∃ a b c d e, p.K = axialExchange a b c d e ∧ onlyV5 p

/-- A common real scale multiplies all six entries, including the potential. -/
def scaledAxial (p : Parameters) (t a b c d e h : ℝ) : Prop :=
  p.K = axialExchange (t * a) (t * b) (t * c) (t * d) (t * e) ∧
  p.v 4 = t * h ∧ onlyV5 p

def isSign (s : ℝ) : Prop := s = 1 ∨ s = -1

def hyc1 (p : Parameters) : Prop :=
  ∃ t s₁ s₂ s₃ h₀ : ℝ, t ≠ 0 ∧ isSign s₁ ∧ isSign s₂ ∧ isSign s₃ ∧
    scaledAxial p t (s₁ / 2) (s₂ / 2) ((s₁ + 2 * s₃) / 18) (s₂ / 2) 1 h₀

def hyc2 (p : Parameters) : Prop :=
  ∃ t s : ℝ, t ≠ 0 ∧ isSign s ∧
    scaledAxial p t (-1 / 2) (-s / 2) (1 / 6) (s / 2) 1 0

def hyc3 (p : Parameters) : Prop :=
  ∃ t s : ℝ, t ≠ 0 ∧ isSign s ∧
    scaledAxial p t (-1) (s / 2) (1 / 3) (-s / 2) 1 0

def hyc4 (p : Parameters) : Prop :=
  let φ := (1 + Real.sqrt 5) / 2
  ∃ t s : ℝ, t ≠ 0 ∧ isSign s ∧
    scaledAxial p t (-(φ + 1) / 2) (s * Real.sqrt φ / 2) ((1 + 3 * φ) / 18)
      (-s * Real.sqrt φ / 2) 1 ((φ - 3) / (18 * φ))

def hyc5 (p : Parameters) : Prop :=
  ∃ t s : ℝ, t ≠ 0 ∧ isSign s ∧
    scaledAxial p t (-1 / 2) (-s * Real.sqrt 2 / 4) (5 / 18) (s * Real.sqrt 2 / 4) 1 (1 / 36)

def hyc6 (p : Parameters) : Prop :=
  ∃ t s x : ℝ, t ≠ 0 ∧ isSign s ∧ x ≠ 1 / 2 ∧ x ≠ -1 / 2 ∧
    scaledAxial p t ((1 - 4 * x ^ 2) / 2) ((s - 2 * x) / 2) ((4 * x ^ 2 - 1) / 18)
      ((s + 2 * x) / 2) 1 (4 * (1 - x ^ 2) / 9)

/-- The common nonvanishing dipole channels of the six axial patterns. -/
def activeDipoles (p : Parameters) : Prop :=
  axialTR p ∧ p.K 2 2 ≠ 0 ∧ (p.K 0 0, p.K 0 1) ≠ (0, 0)

def sw1 (p : Parameters) : Prop :=
  activeDipoles p ∧ p.K 4 4 ≠ 0 ∧ (p.K 7 7, p.K 7 6) = (0, 0) ∧ (p.K 3 3, p.K 3 5) = (0, 0)

def sw2 (p : Parameters) : Prop :=
  activeDipoles p ∧ p.K 4 4 ≠ 0 ∧ (p.K 7 7, p.K 7 6) = (0, 0) ∧ (p.K 3 3, p.K 3 5) ≠ (0, 0)

def sw3 (p : Parameters) : Prop :=
  activeDipoles p ∧ p.K 4 4 = 0 ∧ (p.K 7 7, p.K 7 6) ≠ (0, 0) ∧ (p.K 3 3, p.K 3 5) ≠ (0, 0)

def sw4 (p : Parameters) : Prop :=
  activeDipoles p ∧ p.K 4 4 ≠ 0 ∧ (p.K 7 7, p.K 7 6) ≠ (0, 0) ∧ (p.K 3 3, p.K 3 5) = (0, 0)

def sw5 (p : Parameters) : Prop :=
  activeDipoles p ∧ p.K 4 4 = 0 ∧ (p.K 7 7, p.K 7 6) = (0, 0) ∧ (p.K 3 3, p.K 3 5) ≠ (0, 0)

def sw6 (p : Parameters) : Prop :=
  activeDipoles p ∧ p.K 4 4 = 0 ∧ (p.K 7 7, p.K 7 6) ≠ (0, 0) ∧ (p.K 3 3, p.K 3 5) = (0, 0)

def wkl (p : Parameters) : Prop :=
  ∃ x : ℝ, 0 < x ∧ x ≠ 1 ∧
    p.K = Matrix.diagonal ![-1, -1, -x, 0, (1 - x) ^ 2 / (9 * x), 0, 0, 0] ∧
    p.v 4 = -2 * (1 + 2 * x) * (1 - x) / (9 * x) ∧ onlyV5 p

def zf (p : Parameters) : Prop :=
  ∃ t x : ℝ, t ≠ 0 ∧
    scaledAxial p t (2 * x ^ 2 - 1 / 2) (1 / 2 + x) ((1 - 4 * x ^ 2) / 18)
      (1 / 2 - x) (-1) (4 * (x ^ 2 - 1) / 9)

/-! ### Directed exchange blocks and color conservation -/

/-- Arbitrary coefficients of Z and 3Z² − 2I. -/
def diagonalPotential (p : Parameters) : Prop :=
  ∀ i, i ≠ 2 → i ≠ 4 → p.v i = 0

noncomputable def diagonalField (z h : ℝ) : Fin 8 → ℝ := ![0, 0, z, 0, h, 0, 0, 0]

/-- The real blocks used below. Each argument names an entry in the one-based catalog.
Opposite orientations of the mixed terms are independent. -/
noncomputable def realBlocks (k11 k77 k18 k81 k33 k44 k35 k53 k55 : ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  !![k11, 0,   0,   0,   0,   0,   0,   k18;
     0,   k11, 0,   0,   0,   0,   k18, 0;
     0,   0,   k33, 0,   k35, 0,   0,   0;
     0,   0,   0,   k44, 0,   0,   0,   0;
     0,   0,   k53, 0,   k55, 0,   0,   0;
     0,   0,   0,   0,   0,   k44, 0,   0;
     0,   k81, 0,   0,   0,   0,   k77, 0;
     k81, 0,   0,   0,   0,   0,   0,   k77]

/-- Mixed terms change sign under bond reversal. -/
noncomputable def orientedBlocks (k11 k77 k18 k33 k44 k35 k55 : ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  realBlocks k11 k77 k18 (-k18) k33 k44 k35 (-k35) k55

def izerginKorepin (p : Parameters) : Prop :=
  ∃ l η : ℝ, l * η ≠ 0 ∧
    let a := Real.cosh (5 * η)
    let g := Real.cosh (3 * η)
    let c := Real.cosh η
    let s := Real.sinh (2 * η)
    let t := l / g
    p.K = orientedBlocks (t * (g + s ^ 2) / 2) (t * (g - s ^ 2) / 2)
      (t * Real.sinh (4 * η) / 4) (t * (a + g) / 4) (t * c / 2)
      (t * s * (g + c) / 6) (t * (4 * c + 3 * g - a) / 36) ∧
    p.v = diagonalField 0 (t * (2 * a + c - 3 * g) / 9)

def colorConserving (p : Parameters) : Prop :=
  let x := p.K 0 0
  let y := p.K 0 1
  let u := p.K 0 7
  let w := p.K 0 6
  let r := p.K 3 3
  let s := p.K 3 5
  p.K = !![x,  y, 0,       0,  0,       0, w,  u;
           -y, x, 0,       0,  0,       0, u,  -w;
           0,  0, p.K 2 2, 0,  p.K 2 4, 0, 0,  0;
           0,  0, 0,       r,  0,       s, 0,  0;
           0,  0, p.K 4 2, 0,  p.K 4 4, 0, 0,  0;
           0,  0, 0,       -s, 0,       r, 0,  0;
           -w, u, 0,       0,  0,       0, x,  -y;
           u,  w, 0,       0,  0,       0, y,  x] ∧
  diagonalPotential p

def fkm1 (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧
    let w := t + 1 / t
    p.K = realBlocks (1 / 2) (1 / 2) 0 0 0 (1 / 2) (-1 / (6 * t)) (-t / 6) (w / 18) ∧
    p.v = diagonalField (-w / 3) (-w / 9)

def perkSchultz (p : Parameters) : Prop :=
  ∃ l q : ℝ, l * q ≠ 0 ∧
    let w := q + 1 / q
    p.K = orientedBlocks (-l / 2) (-l / 2) 0 (-l * w / 4) (-l / 2)
      (l * (1 / q - q) / 12) (-l * w / 12) ∧ p.v = 0

def ulsDiagonal (p : Parameters) : Prop :=
  ∃ J : ℝ, J ≠ 0 ∧ p.K = (J / 2) • blbqExchange 1 1 ∧ diagonalPotential p

def xxc (p : Parameters) : Prop :=
  ∃ l x : ℝ, l ≠ 0 ∧
    p.K = Matrix.diagonal ![-l / 2, -l / 2, 0, 0, -2 * l * x / 9, 0, -l / 2, -l / 2] ∧
    p.v = diagonalField 0 (-2 * l * x / 9)

def tlQ (p : Parameters) : Prop :=
  ∃ l q : ℝ, l ≠ 0 ∧ 0 < q ∧
    let z := q ^ 2 + 1 / q ^ 2
    let b := -l * (q + 1 / q) / 4
    p.K = orientedBlocks b (-b) (l * (q - 1 / q) / 4) (-l * z / 4) (l / 2)
      (l * (q ^ 2 - 1 / q ^ 2) / 12) (l * (z + 4) / 36) ∧
    p.v = diagonalField 0 (l * (z - 2) / 9)

def kmz4 (p : Parameters) : Prop :=
  ∃ x : ℝ, p.K = Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, 0, 0, -1 / 2, -1 / 2] ∧
    p.v = diagonalField 0 (-2 * x / 3)

/-! ### Motzkin couplings -/

def freeMotzkin (p : Parameters) : Prop :=
  p.K = Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, -2 / 9, 0, -1 / 2, -1 / 2] ∧
  p.v = diagonalField 0 (-2 / 9)

def fullMotzkin (p : Parameters) : Prop :=
  ∃ g : ℝ, g ≠ 0 ∧
    p.K = orientedBlocks (-(2 + g) / 4) ((g - 2) / 4) (g / 4) (-g / 4) 0
      (g / 12) ((5 * g - 8) / 36) ∧ p.v = diagonalField 0 (-(g + 2) / 9)

def areaMotzkin (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧
    p.K = orientedBlocks (-3 * t / 4) (-t / 4) (t / 4) (-1 / 4) 0
      ((2 * t ^ 2 - 1) / 12) (-1 / 12) ∧ p.v = diagonalField 0 (-t ^ 2 / 3)

def minimalMotzkinI (p : Parameters) : Prop :=
  p.K = realBlocks (-1 / 4) (-1 / 4) (-1 / 4) (-1 / 4) 0 0 (-1 / 6) (-1 / 6) (-1 / 9) ∧
  p.v = diagonalField (1 / 3) (-1 / 9)

def minimalMotzkinII (p : Parameters) : Prop :=
  p.K = realBlocks (-1 / 4) (-1 / 4) (1 / 4) (1 / 4) 0 0 (1 / 6) (1 / 6) (-1 / 9) ∧
  p.v = diagonalField (-1 / 3) (-1 / 9)

def minimalMotzkinInt (p : Parameters) : Prop :=
  p.K = orientedBlocks (-1 / 4) (1 / 4) (1 / 4) (-1 / 4) 0 (1 / 12) (5 / 36) ∧
  p.v = diagonalField 0 (-1 / 9)

/-! ### Single exchange channels and classical chains -/

/-- Exchange confined to the directed entry (a,b), with no condition on its value. -/
def singleChannel (p : Parameters) (a b : Fin 8) : Prop :=
  ∀ i j, (i, j) ≠ (a, b) → p.K i j = 0

def kitaev (p : Parameters) : Prop :=
  p.K 0 1 ≠ 0 ∧ singleChannel p 0 1 ∧ p.v = 0

def kitaevD (p : Parameters) : Prop :=
  p.K 0 1 ≠ 0 ∧ singleChannel p 0 1 ∧ onlyV5 p

def quadraticIsing (p : Parameters) : Prop :=
  p.K 2 2 * p.v 3 ≠ 0 ∧ singleChannel p 2 2 ∧
    ∀ i, i ≠ 3 → i ≠ 4 → p.v i = 0

def classicalDiagonal (p : Parameters) : Prop :=
  (∀ i j, ¬((i = 2 ∨ i = 4) ∧ (j = 2 ∨ j = 4)) → p.K i j = 0) ∧ diagonalPotential p

def classicalIsing (p : Parameters) : Prop :=
  p.K 2 2 ≠ 0 ∧ singleChannel p 2 2 ∧ ∀ i, i ≠ 2 → p.v i = 0

def blumeCapel (p : Parameters) : Prop :=
  p.K 2 2 ≠ 0 ∧ singleChannel p 2 2 ∧ diagonalPotential p

def beg (p : Parameters) : Prop :=
  p.K 4 4 ≠ 0 ∧ (∀ i j, (i, j) ≠ (2, 2) → (i, j) ≠ (4, 4) → p.K i j = 0) ∧
    diagonalPotential p

/-! ### Clock exchange -/

noncomputable def clockP : Fin 8 → ℝ := ![1, 0, 0, 1 / Real.sqrt 2, 0, 0, 0, 0]

noncomputable def clockQ : Fin 8 → ℝ := ![0, 1, 0, 0, 0, -1 / Real.sqrt 2, 0, 0]

noncomputable def clockSymm : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.vecMulVec clockP clockP + Matrix.vecMulVec clockQ clockQ

noncomputable def clockSkew : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.vecMulVec clockQ clockP - Matrix.vecMulVec clockP clockQ

def potts (p : Parameters) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ p.K = (-t) • clockSymm ∧ p.v = diagonalField 0 t

def chiralPotts (p : Parameters) : Prop :=
  ∃ t l a b : ℝ, t ≠ 0 ∧ 0 < l ∧ Real.cos a = l * Real.cos b ∧
    p.K = (-(2 * t * l / Real.sqrt 3)) •
      (Real.cos (b / 3) • clockSymm + Real.sin (b / 3) • clockSkew) ∧
    p.v = diagonalField (-2 * t * Real.sin (a / 3)) (2 * t / Real.sqrt 3 * Real.cos (a / 3))

def superintegrablePotts (p : Parameters) : Prop :=
  ∃ t l : ℝ, t ≠ 0 ∧ 0 < l ∧
    p.K = (-t * l) • (clockSymm + (1 / Real.sqrt 3) • clockSkew) ∧
    p.v = diagonalField (-t) t

/-! ### Rank of the symmetric dipole exchange -/

/-- A symmetric bilinear coupling of rank zero vanishes on every pair of generators. -/
def freeSpins (p : Parameters) : Prop := p.K = 0

/-- The axis has three dipole coordinates, extended by zero on the quadrupoles. -/
noncomputable def axis (n : Fin 8 → ℝ) : Spin.Mat 2 :=
  ∑ a, (n a : ℂ) • generator a

/-- A signed rank-one exchange with a nontrivial orthogonal projector preserved by
both its spin component and the one-site potential. -/
def rankOneCommonProjector (p : Parameters) : Prop :=
  ∃ (c : ℝ) (n : Fin 8 → ℝ), c ≠ 0 ∧ (∀ a, 3 ≤ a.val → n a = 0) ∧
    (∑ a, n a ^ 2) = 1 ∧ (∀ a b, p.K a b = c * n a * n b) ∧
    ∃ P : Spin.Mat 2, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      Commute P (axis n) ∧ Commute P (potential p)

/-- A signed rank-one exchange such that no nontrivial orthogonal projector commutes with
both its spin component and the one-site potential. -/
def rankOneNoCommonProjector (p : Parameters) : Prop :=
  ∃ (c : ℝ) (n : Fin 8 → ℝ), c ≠ 0 ∧ (∀ a, 3 ≤ a.val → n a = 0) ∧
    (∑ a, n a ^ 2) = 1 ∧ (∀ a b, p.K a b = c * n a * n b) ∧
    ¬∃ P : Spin.Mat 2, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      Commute P (axis n) ∧ Commute P (potential p)

/-- The principal block corresponding to the three dipoles. -/
noncomputable def dipoleBlock (p : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  p.K.submatrix ![0, 1, 2] ![0, 1, 2]

/-- At rank two, the trace is the sum of the two nonzero eigenvalues.
Twice the trace of the square minus the square of the trace is their squared difference. -/
def equalMagnitudeTest (p : Parameters) : Prop :=
  let J := dipoleBlock p
  J.trace = 0 ∨ J.trace ^ 2 = 2 * (J * J).trace

def rankTwoEqualMagnitude (p : Parameters) : Prop :=
  symmetricBilinear p ∧ (dipoleBlock p).rank = 2 ∧ equalMagnitudeTest p

def rankTwoUnequalMagnitude (p : Parameters) : Prop :=
  symmetricBilinear p ∧ (dipoleBlock p).rank = 2 ∧ ¬equalMagnitudeTest p

def rankThree (p : Parameters) : Prop :=
  symmetricBilinear p ∧ (dipoleBlock p).rank = 3

end Lean4QIntegrability.SpinOneNearestNeighbor
