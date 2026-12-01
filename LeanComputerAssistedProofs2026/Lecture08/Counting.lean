import Mathlib

section Finsets
open Finset
-- # Basic counting with sets

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β)


-- What we want to do?

-- counting number of functions s → t

#check card

-- why doesn't this work??
example : card Finset (s → t) = (card t)^(card s) := by simp

#check Finset (α → β)

/-
How do I count injective functions
* between fintypes
* between finsets
-/
-- counting subsets

end Finsets

-- number of subsets of (Fin n) is 2^n

-- Principle of inclusion and exclusion?
-- * write it as a statement
-- * prove it (using mathlib)

section Fintypes
open Fintype
-- # Basic counting with types

variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]

example : Fintype.card (α → β) = (Fintype.card β)^(Fintype.card α) := by simp
  -- or ``exact Fintype.card_fun``

-- this didn't work because ``card`` is Finset.card
-- now works, as we properly closed the section
example : card (α → β) = (card β)^(card α) := by simp

-- import Mathlib.Data.Fintype.Card
-- import Mathlib.Logic.Equiv.Fin

-- We prove the statement for 'Fin n' instead of arbitrary 'α'
example (n : ℕ) : card (Fin n → β) = (card β) ^ n := by
  induction n with
  | zero =>
    -- Base Case: n = 0
    -- card (Fin 0 → β) is 1. (card β) ^ 0 is 1.
    simp
  | succ n ih =>
    -- Inductive Step: n -> n + 1
    -- 1. Use the equivalence: (Fin (n+1) → β) ≃ β × (Fin n → β)
    rw [Fintype.card_congr (Fin.consEquiv _ _)]

    -- 2. Apply the rule: card (A × B) = card A * card B
    rw [card_prod]

    -- 3. Use the inductive hypothesis (substitute the known value for n)
    rw [ih]

    -- 4. Finish with the definition of power: x * x^n = x^(n+1)
    -- (Lean solves this ring arithmetic automatically or via simple definition)
    rfl


open Fintype

variable {β : Type*} [Fintype β]

lemma card_fin_arrow (n : ℕ) : card (Fin n → β) = (card β) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Fix: Use explicit (fun _ => β) and do not apply it to a second argument
    rw [Fintype.card_congr (Fin.consEquiv (fun _ => β))]

    -- Now the type is a Product: β × (Fin n → β)
    rw [card_prod]

    -- Substitute the inductive hypothesis
    rw [ih]

    -- card β * (card β)^n = (card β)^(n+1)
    rfl



#eval (5.descFactorial 2)

example : Fintype.card (α ↪ β) = (Fintype.card β).descFactorial (Fintype.card α) := by
  simp [Fintype.card_embedding_eq]

end Fintypes
