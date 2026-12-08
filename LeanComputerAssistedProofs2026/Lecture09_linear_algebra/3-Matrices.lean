import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# 1. Working with a matrix

Here is a two-by-three matrix over the rationals. Read `!![...]` one row at a
time. A semicolon starts the next row. Lean uses `Fin 2` for the two possible
row indices, 0 and 1, and `Fin 3` for the three column indices, 0, 1, and 2.
-/

namespace LinearAlgebraExperiments

open scoped Matrix

/-- Our running example. The third column is the sum of the first two. -/
def sample : Matrix (Fin 2) (Fin 3) ℚ := !![1, 0, 1; 0, 1, 1]

-- A matrix takes two arguments. Read `sample 1 0` as “row 1, column 0”.
#eval sample 1 0    -- 0
example : sample 1 2 = 1 := rfl

/-!
## Rows, columns, and transpose

What type should the first row have? A row assigns a rational number to each
of three column indices. A column assigns one to each of two row indices.
Use `#check` to see the types. Use `List.ofFn` to print the coordinates of a
function on `Fin n` in order.
-/

#check (sample.row 0 : Fin 3 → ℚ)
#check (sample.col 2 : Fin 2 → ℚ)
#eval List.ofFn (sample.row 0)    -- [1, 0, 1]
#eval List.ofFn (sample.col 2)    -- [1, 1]

#check (sampleᵀ : Matrix (Fin 3) (Fin 2) ℚ)

-- Transposing swaps the indices. Unfolding transpose proves this by reflexivity.
example (i : Fin 2) (j : Fin 3) : sampleᵀ j i = sample i j := rfl

/-!
## Multiplying a vector and multiplying a matrix

The notation `![2, 3, 5]` gives a vector with three coordinates. Each row
of `sample` takes its dot product with this vector. Predict the two output
coordinates before evaluating the product.
-/

#check (sample *ᵥ ![2, 3, 5] : Fin 2 → ℚ)
#eval List.ofFn (sample *ᵥ ![2, 3, 5])    -- [7, 8]

-- The two columns below are the first two coordinate vectors of ℚ³.
private def firstTwo : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 0, 0]

-- Multiplying by firstTwo on the right selects the first two columns of sample.
-- The inner dimensions match (both 3). The outer dimensions give the result's shape.
#check (sample * firstTwo : Matrix (Fin 2) (Fin 2) ℚ)
#eval List.ofFn (fun i => List.ofFn ((sample * firstTwo).row i))    -- [[1, 0], [0, 1]]

/-!
## From a concrete matrix to any finite size

For dimensions `m n : ℕ` and a field `K`, write `Matrix (Fin m) (Fin n) K`.
The first two arguments of `Matrix` are **types of indices**. Mathlib can
therefore also use named labels as indices. For example, `Matrix ℕ ℕ K`
has infinitely many rows and columns, one for each natural number.
-/

section Sizes

variable {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)

-- Supply a row and a column to get one scalar.
example (i : Fin m) (j : Fin n) : K := A i j

-- To build a matrix of variable size, give a formula for its (i, j) entry.
example (u : Fin m → K) (v : Fin n → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => u i * v j

-- Supply a vector with n coordinates to get a vector with m coordinates.
#check (A.mulVec : (Fin n → K) → (Fin m → K))

end Sizes

/-!
In `Composition.lean` we turn to linear maps between vector spaces over a
field. We will package a function together with proofs of its two linearity
laws, then compose two such maps.
-/

end LinearAlgebraExperiments
