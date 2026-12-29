import Lax641446.TowerSpanWriters
import Lax641446.MatrixIteration

/-!
---
title: Reading ordered rational tuples in polynomial time
type: construction
---
Each row gives the coordinates of one tuple, newest first. Every
parent has the same number of successors. Integer division of the
row number by this number retrieves the parent, and the remainder
selects a successor from a fixed field table.
-/
namespace Lax641446.TowerTupleWriters
open Lax641446.GapReduction Lax641446.SpanWriters Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.TowerTupleList

axiom coordinates {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2) :
    ∃ V : Table K, Reads e V ∧ ∀ F (t : Fin (sizeOfList e s (width F)))
      (i : Fin (level s (width F)+1)),
      V (encodeFormula F) t i=tuple e s (level s (width F)) t i

end Lax641446.TowerTupleWriters
