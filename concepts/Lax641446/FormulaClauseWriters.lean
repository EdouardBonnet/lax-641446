import Lax641446.FormulaNameWriters

/-!
---
title: A polynomial-time lookup of the Boolean clause table
type: construction
---
Supply the formula and three unary address numbers. For a fixed sign
pattern, a bounded search over clauses tests all three first-occurrence
positions and signs. This is the Boolean table used by interpolation.
-/
namespace Lax641446.FormulaClauseWriters
open Lax641446.FormulaAddresses Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.ClauseGates

def input (F : Formula) (s : Fin 3 → ℕ) :=
  encodePair (encodeFormula F,encodePair (unary (s 0),encodePair (unary (s 1),unary (s 2))))

def slots (F : Formula) (s : Fin 3 → ℕ) (i : Fin 3) :=
  Finset.univ.filter fun j : Fin (width F) => (s i).testBit j.val

axiom lookup (a : Fin 3 → Bool) :
    ∃ f : BitString → Bool, Polytime id encodeBool f ∧
    ∀ (F : Formula) (s : Fin 3 → ℕ), (∀ i, s i < 2^(width F)) →
      ∀ (K : Type) [Field K], publicValue F (address F) (slots F s) a =
        if f (input F s) then (1:K) else 0

end Lax641446.FormulaClauseWriters
