/-
Copyright (c) 2025 Robert Šámal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Šámal, Bhavik Mehta, Kevin Buzzard
-/
import Mathlib.Tactic
/-! imports all the Lean tactics

# Conversion between finite Set and Finset

--/

-- Let X be a type
variable (X : Type)


-- Forget the enumeration:
example (t : Finset X) : Set X :=
  (t : Set X)

-- Recover an enumeration using classical choice:
noncomputable example (s : Set X) (h : s.Finite) : Finset X :=
  h.toFinset

/--/
# `Finset X` is a lattice

Recall that a lattice is just a partially ordered set where every pair {a,b} of elements has
an inf `a ⊓ b` and a sup `a ⊔ b`. The type of finite subsets of `X`, ordered by inclusion,
has this property (because the union or intersection of two finite sets is finite).
This lattice structure is inbuilt in Lean.

-/

-- Assume the law of the excluded middle (i.e. that every statement is either true or false)
open scoped Classical

-- Don't worry about whether functions are computable
noncomputable section

-- Then, finally, the type of finite subsets of X has a lattice structure
example : Lattice (Finset X) :=
  inferInstance

-- the system knows this fact automatically so this just works:
example (a b : Finset X) : Finset X :=
  a ⊔ b

example (a b : Finset X) : a ∪ b = a ⊔ b := by
  rfl

-- sups (and infs) make sense

-- The lattice also has a `⊥`, the smallest finite subset of `X`, namely the empty set.
example : Finset X :=
  ⊥

example : (⊥ : Finset X) = (∅ : Finset X) := by
  rfl

-- But for general `X` it does not have a `⊤`, because if `X` is infinite then it doesn't
-- have a largest finite subset
-- example : Finset X := ⊤ -- uncomment for error

-- When we specify that X is a finite type, it works
example [Fintype X] : Finset X := ⊤

-- Why this does not work?
-- example [Finite X] : Finset X := ⊤

-- If `Y` is another type, then you can push finsets forward along maps from X to Y
-- using `Finset.image`
variable (Y : Type) (f : X → Y)

example (S : Finset X) : Finset Y :=
  Finset.image f S
--  f '' S
  -- We cannot do ``f '' S`` though -- that has type ``Set Y``, not ``Finset Y``

-- You can use dot notation to make this shorter
example (S : Finset X) : Finset Y :=
  S.image f

-- to make this work, we would need to assume f is injective, or something
--example (T : Finset Y) : Finset X :=
--  T.preimage f

-- See if you can prove these. You'll have to figure out the basic API
-- for `Finset.image`. These theorems are in the library -- your job is simply to find them.
example (S : Finset X) (y : Y) : y ∈ S.image f ↔ ∃ x ∈ S, f x = y := by
  sorry

example (S : Finset X) (x : X) (hx : x ∈ S) : f x ∈ S.image f := by
  sorry

-- Check that `Finset.image` preserves `≤` (which remember is defined to mean `⊆`)
-- You might have to prove this one directly, using the stuff you discovered above,
-- if you can't find it in the library.
example (S T : Finset X) (h : S ≤ T) : S.image f ≤ T.image f := by
  sorry


---


#synth Union (Finset ℕ)           -- allows me to use ∪ on Finsets
#synth Inter (Finset ℕ)           -- allows me to use ∩ on Finsets
#synth Insert ℕ (Finset ℕ)        -- allows me to use insert
#synth EmptyCollection (Finset ℕ) -- allows me to use ∅
#synth HasSubset (Finset ℕ)       -- ⊆
#synth SDiff (Finset ℕ)           -- \
#synth Singleton ℕ (Finset ℕ)     -- {x}

#check Finset.biUnion             -- bounded indexed union
variable (s : Finset ℕ) (a : ℕ)
#check s.erase a              -- erase an element
#check Finset.image
#check Finset.filter
#check Finset.range
#check (· ⁻¹' ·)



/-
# Lists and Multisets

-/

def L : List ℕ := [5,1,4,3]
#check L


def S : Finset ℕ := {5,4,1,3}
#check S
#eval S

#check L = S   -- checks that this is a well-typed proposition
#check L.toFinset = S   -- checks that this is a well-typed proposition
#eval (L.toFinset = S)  -- computes whether it is true
#eval decide (L.toFinset = S)  -- computes whether it is true


example : (S = L.toFinset) := by
  decide


#eval S.sort (· ≤ ·)


def xs : List ℕ := [1, 4, 1, 5, 9]

-- BUILDING LISTS
#check ([] : List ℕ)          -- empty list
#eval 3 :: xs                 -- prepend one element
#eval 3 :: xs ++ [2, 6]            -- concatenate lists

example : [3, 1, 3] = 3 :: 1 :: 3 :: [] := by rfl

-- BASIC OPERATIONS (return new values; do not modify xs)
#eval xs.length                -- 5
#eval [1, 2, 3].reverse         -- [3, 2, 1]
#eval xs.take 3                 -- take first 3
#eval xs.drop 2                 -- drop first 2
#eval List.range 5              -- [0, 1, 2, 3, 4]

example (x : List ℕ)(n : ℕ) : x = (x.take n) ++ (x.drop n) := by
  sorry

-- INDEXING: starts at 0
#eval xs[1]                    -- 4; requires a proof of valid index
                               --    (here Lean finds it automatically)
#eval xs[1]?                   -- some 4
#eval xs[10]?                  -- none

-- TRANSFORMING AND FILTERING
#eval xs.map (fun x => x + 1)   -- add one
#eval xs.map (· + 1)           -- same, using anonymous-function notation
#eval xs.filter (fun x => x > 1) --

-- Accumulate from left to right, starting with 0:
#eval xs.foldl (fun s x => s + x) 0  -- 7

-- MEMBERSHIP AND EQUALITY
#check (3 ∈ xs)                -- Prop
#eval (3 ∈ xs)                 -- true
example : 3 ∈ xs := by decide
example : 4 ∈ xs := by decide
example : xs ≠ [1,4,1,9,5] := by decide  -- order matters
example : xs ≠ [1,4,5,9] := by decide     -- repetitions matter

-- RECURSION: every list is either [] or a :: as
def doubleAll : List Nat → List Nat
  | [] => []
  | a :: as => (2 * a) :: doubleAll as

#eval doubleAll xs             --

-- INDUCTION: one case for each constructor
example (ys : List Nat) : (doubleAll ys).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons a as ih =>
      simp [doubleAll, ih]

#print List

-- USING AN EXISTING LIBRARY THEOREM
example {α : Type} (as bs : List α) :
    (as ++ bs).length = as.length + bs.length := by
  exact List.length_append
