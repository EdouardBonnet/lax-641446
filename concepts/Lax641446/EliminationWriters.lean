import Lax641446.MatrixIteration
import Lax641446.RowElimination

/-!
---
title: Polynomial-time elimination for the ordered equation list
type: construction
---
Store the generator matrix, initially the identity. Scan the left
sides for the first nonzero value, normalize the corresponding row
and project the other rows. A missing pivot gives the identity update.
-/
namespace Lax641446.EliminationWriters
open Lax641446.SpanWriters Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.RowElimination Lax641446.MatrixIteration

def rows {K : Type} (n m : ℕ) (M : Grid K) : List (Row K m) :=
  (List.range n).map fun i => fun j => M i j

axiom kernel {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (n m : BitString → ℕ) (A : Table K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (ha : Reads e A) :
    ∃ B : Table K, Reads e B ∧ ∀ z,
      rows (m z) (m z) (B z) = solve (rows (n z) (m z) (A z))

end Lax641446.EliminationWriters
