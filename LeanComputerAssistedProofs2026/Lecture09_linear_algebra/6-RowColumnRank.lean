import Linear_algebra.MatrixSpaces
import Mathlib.Tactic.FinCases

/-!
# 4. Row rank equals column rank

Let `A` be a finite rectangular matrix over a field. Mathlib defines
`A.rank` as the dimension of the image of multiplication by `A` on column
vectors. This image is the column space, since `A *ᵥ x` is the linear
combination of the columns with coefficients `x`.

For an `m`-by-`n` matrix the input has type `Fin n → K` and the output
has type `Fin m → K`. A basis can have other labels, so the proofs below
call the two index types `Row` and `Col`. The hypotheses `[Finite Row]`
and `[Finite Col]` say that there are only finitely many of each.
Lean already knows this for every `Fin n`.
-/

namespace LinearAlgebraExperiments

open scoped Matrix

variable {K Row Col : Type*} [Field K]

/-- The textbook equality, using mathlib's two descriptions of matrix rank. -/
theorem rowRank_eq_colRank_mathlib [Finite Row] [Finite Col] (A : Matrix Row Col K) :
    rowRank A = colRank A := by
  let := Fintype.ofFinite Col
  calc
    rowRank A = A.rank := A.rank_eq_finrank_span_row.symm
    _ = colRank A := A.rank_eq_finrank_span_cols

/-!
## The factorization proof

Write `f` for the linear map given by `A` and `r` for its rank. We can
perform `f` in two steps, then compose the maps as in `Composition.lean`.

    (Col → K)  ── x ↦ f x ──▶  image(f)  ── inclusion ──▶  (Row → K)
                 C                         B

A basis of the image has `r` vectors. Relative to that basis, `C` has `r`
rows and records the coefficients of each column of `A`. The columns of
`B` are the basis vectors written in the original coordinates. Thus
`A = B * C`. The order of the factors records that we apply `C` first.
-/

section Factorization

/-- A matrix of rank `r` factors through a coordinate space with `r` coordinates. -/
theorem exists_rank_factorization [Finite Row] [Fintype Col] (A : Matrix Row Col K) :
    ∃ (B : Matrix Row (Fin A.rank) K) (C : Matrix (Fin A.rank) Col K), A = B * C := by
  classical
  let := Fintype.ofFinite Row
  let f := A.mulVecLin
  -- The image has dimension A.rank, so its chosen basis is indexed by Fin A.rank.
  let b : Module.Basis (Fin A.rank) K (LinearMap.range f) :=
    Module.finBasis K (LinearMap.range f)
  let domain := Pi.basisFun K Col
  let codomain := Pi.basisFun K Row
  -- `rangeRestrict` pairs f x with a proof that it lies in the image.
  -- `subtype` takes the underlying vector. Their composite sends x to f x.
  have factor : (LinearMap.range f).subtype.comp f.rangeRestrict = f := rfl
  -- In the entry formula from MatrixSpaces.lean, the source basis labels columns
  -- and the target basis labels rows. This gives B and C their required shapes.
  refine ⟨LinearMap.toMatrix b codomain (LinearMap.range f).subtype,
    LinearMap.toMatrix domain b f.rangeRestrict, ?_⟩
  -- In the standard bases, converting A to a linear map gives f = A.mulVecLin.
  -- The first equality converts that map back to its matrix.
  calc
    A = LinearMap.toMatrix domain codomain f := (LinearMap.toMatrix_toLin domain codomain A).symm
    _ = LinearMap.toMatrix domain codomain ((LinearMap.range f).subtype.comp f.rangeRestrict) :=
      congrArg (LinearMap.toMatrix domain codomain) factor.symm
    _ = _ := LinearMap.toMatrix_comp domain b codomain (LinearMap.range f).subtype f.rangeRestrict

/-!
## Get one inequality, then turn the matrix around

Transposing gives `Aᵀ = Cᵀ * Bᵀ`. Every output of this product is an
output of `Cᵀ`, and `Cᵀ` has only `r` columns. Follow those two bounds
in the `calc` below. The intermediate index type `Fin A.rank` remembers
exactly which number `r` is.
-/

/-- Transposing the factorization bounds the rank of the transpose by the original rank. -/
theorem rank_transpose_le_of_factorization [Fintype Row] [Fintype Col] (A : Matrix Row Col K) :
    Aᵀ.rank ≤ A.rank := by
  obtain ⟨B, C, h⟩ := exists_rank_factorization A
  have ht : Aᵀ = Cᵀ * Bᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose h
  calc
    Aᵀ.rank = (Cᵀ * Bᵀ).rank := congrArg Matrix.rank ht
    _ ≤ Cᵀ.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin A.rank) := Matrix.rank_le_card_width _
    _ = A.rank := Fintype.card_fin _

end Factorization

/-- The row space and the column space of a finite matrix over a field have equal dimensions. -/
theorem rowRank_eq_colRank [Finite Row] [Finite Col] (A : Matrix Row Col K) :
    rowRank A = colRank A := by
  -- The statement needs finiteness. The matrix operations in the proof use enumerations.
  let := Fintype.ofFinite Row
  let := Fintype.ofFinite Col
  have backward : A.rank ≤ Aᵀ.rank := by
    simpa only [Matrix.transpose_transpose] using rank_transpose_le_of_factorization Aᵀ
  calc
    rowRank A = Aᵀ.rank := by
      rw [rowRank, rowSpace, Aᵀ.rank_eq_finrank_span_cols, Matrix.col_transpose]
    _ = A.rank := le_antisymm (rank_transpose_le_of_factorization A) backward
    _ = colRank A := A.rank_eq_finrank_span_cols

-- Specialize the theorem to natural-number dimensions. Lean infers both finiteness proofs.
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : rowRank A = colRank A :=
  rowRank_eq_colRank A

/-!
## Check the 2-by-3 example

In the first lesson we multiplied `sample` by a matrix whose columns
were the first two coordinate vectors of ℚ³ and got the identity on ℚ².
That gives a recipe for a preimage. Given `(a, b)`, choose `(a, b, 0)`.
Multiplying by `sample` gives `(a + 0, b + 0) = (a, b)`. Its image is
therefore all of ℚ², written `⊤` in Lean, and its rank is two.
-/

private theorem sample_mul (x : Fin 3 → ℚ) :
    sample.mulVec x = ![x 0 + x 2, x 1 + x 2] := by
  ext i
  fin_cases i <;> simp [sample, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem sample_rank : sample.rank = 2 := by
  have onto : Function.Surjective sample.mulVecLin := by
    intro w
    refine ⟨![w 0, w 1, 0], ?_⟩
    rw [Matrix.mulVecLin_apply, sample_mul]
    ext i
    fin_cases i <;> simp
  rw [Matrix.rank, LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_pi]
  rfl

example : rowRank sample = 2 ∧ colRank sample = 2 := by
  have cols : colRank sample = 2 := sample.rank_eq_finrank_span_cols.symm.trans sample_rank
  exact ⟨(rowRank_eq_colRank sample).trans cols, cols⟩

end LinearAlgebraExperiments
