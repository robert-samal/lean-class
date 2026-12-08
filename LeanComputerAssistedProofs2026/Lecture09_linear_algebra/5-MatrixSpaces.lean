import Linear_algebra.Matrices
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 3. From rows and columns to vector spaces

Return to the two-by-three matrix from the first lesson. Its rows live in ℚ³
and its columns in ℚ². What spaces do they span? Which dimensions should Lean
compare when we ask whether the row rank equals the column rank?

This lesson draws on the subspaces, dimensions, finitely supported coordinates,
and bases in Sheets 1–4 of Bhavik Mehta and Kevin Buzzard's *Formalising
Mathematics*, Section 13.
-/

namespace LinearAlgebraExperiments

open Module (Basis finrank)

section Spans

variable {K : Type*} [Field K]

-- If m and n count the rows and columns, these are the two ambient spaces.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (i : Fin m) : Fin n → K := A.row i
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (j : Fin n) : Fin m → K := A.col j

/-!
A span only needs to know which vectors generate it. We can therefore name
the types of row and column labels `Row` and `Col` in the definitions.
Taking `Row = Fin 2` and `Col = Fin 3` recovers the running example.

`Set.range A.row` is the set of vectors that occur as rows of `A`.
`Submodule.span K` is the mathlib operation that takes all their finite
linear combinations. Over our field its result is a subspace.
-/

variable {Row Col : Type*}

/-- The rows span a subspace of the vectors with one coordinate per column. -/
abbrev rowSpace (A : Matrix Row Col K) : Subspace K (Col → K) :=
  Submodule.span K (Set.range A.row)

/-- The columns span a subspace of the vectors with one coordinate per row. -/
abbrev colSpace (A : Matrix Row Col K) : Subspace K (Row → K) :=
  Submodule.span K (Set.range A.col)

theorem row_mem_rowSpace (A : Matrix Row Col K) (i : Row) : A.row i ∈ rowSpace A := by
  -- It suffices to show that this vector occurs among the generators.
  apply Submodule.subset_span
  -- Membership in the range asks for a row index and an equality.
  exact ⟨i, rfl⟩

-- A subspace is closed under addition and scalar multiplication.
example (c : ℚ) : sample.row 0 + c • sample.row 1 ∈ rowSpace sample := by
  apply (rowSpace sample).add_mem (row_mem_rowSpace sample 0)
  exact (rowSpace sample).smul_mem c (row_mem_rowSpace sample 1)

-- For a finite matrix these spans are finite-dimensional. In `finrank K S`
-- Lean reads the subspace S as a vector space in its own right.
/-- Dimension of the span of the rows. -/
noncomputable def rowRank (A : Matrix Row Col K) : ℕ := finrank K (rowSpace A)

/-- Dimension of the span of the columns. -/
noncomputable def colRank (A : Matrix Row Col K) : ℕ := finrank K (colSpace A)

end Spans

/-!
## Reading a dimension argument

Here is the intersection problem from Sheet 2. Two five-dimensional subspaces
of a nine-dimensional space must meet in more than the zero vector.
Lean writes `S ⊔ T` for their sum, `S ⊓ T` for their intersection, and `⊥`
for the zero subspace. The hypothesis `[FiniteDimensional K V]` lets Lean
apply the usual dimension bounds.
-/

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

example (S T : Subspace K V) (hV : finrank K V = 9)
    (hS : finrank K S = 5) (hT : finrank K T = 5) : S ⊓ T ≠ ⊥ := by
  intro hzero
  have dims := Submodule.finrank_sup_add_finrank_inf_eq S T
  have bound := Submodule.finrank_le (S ⊔ T)
  rw [hzero, finrank_bot, hS, hT] at dims
  -- The sum would have dimension ten, yet it sits inside a space of dimension nine.
  omega

end Dimension

/-!
## Which way round does a basis matrix go?

For a basis `b`, a vector `x` has coordinates `b.repr x`. The type `I →₀ K`
from Sheet 3 records the indices of its nonzero coordinates in a finite set
called its support. With a finite basis we can sum over every index to
recover `x`, as in Sheet 4.

For the quarter turn in `Composition.lean`, column 0 was the image of
`![1, 0]` in standard coordinates. The entry formula below does the same
calculation with any chosen source and target bases.
-/

section BasisCoordinates

variable {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable (b : Basis I K V) (c : Basis J K W) (x : V)

#check (b.repr x : I →₀ K)
#check ((b.repr x).support : Finset I)

example [Fintype I] : ∑ i, b.repr x i • b i = x := b.sum_repr x

-- Column i contains the coordinates of f (b i) in the target basis c.
-- Its j-th entry is therefore the coefficient of c j in that vector.
variable [Fintype I] [Fintype J] [DecidableEq I] (f : V →ₗ[K] W)

#check (LinearMap.toMatrix b c f : Matrix J I K)
example (i : I) (j : J) : LinearMap.toMatrix b c f j i = c.repr (f (b i)) j :=
  LinearMap.toMatrix_apply b c f j i

end BasisCoordinates

/-!
In `RowColumnRank.lean` we choose a basis for the image of a matrix.
The entry rule above tells us how to write its columns in that basis.
-/

end LinearAlgebraExperiments
