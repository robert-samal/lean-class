import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases

/-!
# 2. Composing linear maps

`Matrices.lean` introduced multiplication of a matrix by a column vector.
For a fixed matrix, that operation preserves addition and scalar multiplication.
Here we use those two properties to prove that a composite of linear maps is linear.
Continue with `MatrixSpaces.lean` for row and column spaces and `RowColumnRank.lean`
for their dimensions. You can practise the proofs in `Exercises.lean`.

To declare a vector space, we first give Lean a scalar field `[Field K]`.
`[AddCommGroup V]` gives the vectors addition, zero and additive inverses.
With these in place, `[Module K V]` is mathlib's spelling for a vector space
structure on `V` over `K`. We write `c • x` for the scalar `c : K` acting
on the vector `x : V`. The square brackets let Lean find these structures
when we choose particular spaces, such as the rational plane below.
-/

namespace LinearAlgebraExperiments

section Composition

variable {K V W U : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U]

-- Start with a vector-space law from Sheet 1 of the vector spaces notes.
example (c : K) (x y : V) : c • (x + y) = c • x + c • y := smul_add c x y

-- A term of type `V →ₗ[K] W` is a function bundled with its two linearity laws.
variable (g : W →ₗ[K] U) (f : V →ₗ[K] W)

example (x y : V) : f (x + y) = f x + f y := f.map_add x y
example (c : K) (x : V) : f (c • x) = c • f x := f.map_smul c x

-- On each line, the InfoView shows what kind of object the expression gives.
#check (g ∘ f)  -- V → U, the function x ↦ g (f x)
#check g.comp f  -- V →ₗ[K] U, with the linearity proofs included

-- Mathlib supplies the composite. Applying it to x gives g (f x) by definition.
example : V →ₗ[K] U := g.comp f
example (x : V) : (g.comp f) x = g (f x) := rfl

/-- Build the composite by checking its two linearity laws. -/
def composeFromLaws (g : W →ₗ[K] U) (f : V →ₗ[K] W) : V →ₗ[K] U where
  toFun x := g (f x)
  map_add' x y := by
    -- Place the cursor after the first rewrite. The remaining goal is additivity of g.
    rw [f.map_add]
    rw [g.map_add]
  map_smul' c x := by
    -- `change` spells out the goal with the same notation as the examples above.
    change g (f (c • x)) = c • g (f x)
    rw [f.map_smul, g.map_smul]

/-- The constructed map and mathlib's composite agree at every input. -/
theorem composeFromLaws_eq_comp : composeFromLaws g f = g.comp f := by
  -- LinearMap.ext reduces equality of the bundled maps to pointwise equality.
  apply LinearMap.ext
  intro x
  rfl

end Composition

/-!
## Test the order of composition

Let `i` send a rational number to the horizontal axis of the rational plane,
and let `p` read the first coordinate. Predict the output of each `#eval`.
Which composite is the identity on its domain?
-/

section Example

private def i : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inl ℚ ℚ ℚ
private def p : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ

#eval (p.comp i) (3 / 2)           -- 3/2
#eval (i.comp p) (3 / 2, 1 / 3)    -- (3/2, 0)

example (q : ℚ) : (p.comp i) q = q := rfl
example (v : ℚ × ℚ) : (i.comp p) v = (v.1, 0) := rfl

end Example

/-!
## What is the matrix of a quarter turn?

Rotate the rational plane a quarter turn counterclockwise about the origin.
The rule is `(x, y) ↦ (-y, x)`. We use `Fin 2 → ℚ` for the plane so that
the same vector can be passed to a linear map or multiplied by a matrix.
Lean writes `![x, y]` for the vector with coordinates `x` and `y`.
-/

section QuarterTurn

open scoped Matrix

/-- Rotate a vector in ℚ² counterclockwise by 90 degrees. -/
def quarterTurn : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![-v 1, v 0]
  map_add' u v := by
    -- Equality of vectors means equality at both coordinates.
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp

-- Where do the two standard basis vectors go?
#eval List.ofFn (quarterTurn ![1, 0])    -- [0, 1]
#eval List.ofFn (quarterTurn ![0, 1])    -- [-1, 0]

-- Write those two answers as columns. The matrix literal lists its entries by row.
def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

/-- The prime in `toMatrix'` selects the standard coordinate bases. -/
theorem toMatrix_quarterTurn : LinearMap.toMatrix' quarterTurn = quarterTurnMatrix := by
  ext i j
  -- Entry (i, j) is coordinate i of the image of the j-th basis vector.
  rw [LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, quarterTurnMatrix]

-- Multiplying by this matrix now agrees with the original rule for every input.
example (v : Fin 2 → ℚ) : quarterTurnMatrix *ᵥ v = quarterTurn v := by
  rw [← toMatrix_quarterTurn, LinearMap.toMatrix'_mulVec]

#eval List.ofFn (quarterTurnMatrix *ᵥ ![3, 4])    -- [-4, 3]

end QuarterTurn

/-!
## Back to matrix multiplication

The function `A.mulVec` from the first lesson comes bundled with its linearity
proofs as `A.mulVecLin`. Read the product `B * A` from right to left when it
acts on a vector. The output of `A` has exactly the type that `B` expects.
-/

section MatrixMaps

variable {K : Type*} [Field K] {l m n : ℕ}
variable (B : Matrix (Fin l) (Fin m) K) (A : Matrix (Fin m) (Fin n) K)

#check (A.mulVecLin : (Fin n → K) →ₗ[K] (Fin m → K))
example : (B * A).mulVecLin = B.mulVecLin.comp A.mulVecLin := Matrix.mulVecLin_mul B A

end MatrixMaps

end LinearAlgebraExperiments
