import Lax641446.TowerTupleWriters

/-!
---
title: Polynomial-time evaluation matrix for the rational tuples
type: construction
---
Split a column index into the base exponent and the monomial
digits. Take the product on the ordered tuple and apply the
common denominator at the base coordinate.
-/
namespace Lax641446.TowerValueWriters
open Lax641446.GapReduction Lax641446.SpanWriters Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.TowerMatrixCode Lax641446.TowerTupleList

def matrix {K : Type} [Field K] [DecidableEq K] {q : ℕ} (e : Fin q ≃ K) (s n : ℕ)
    (t : Fin (enumerate e s n).length) (a : Fin (dimension (2^s) n)) :=
  Lax641446.TowerMatrixValues.entry (2^s) n (bound (2^s) n)
    (Lax641446.TowerGroundMatrix.width (2^s) (bound (2^s) n)) (tuple e s n t) a

axiom entries {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2) :
    ∃ V : Table K, Reads e V ∧ ∀ F (t : Fin (sizeOfList e s (width F)))
      (a : Fin (dimension (2^s) (level s (width F)))),
      V (encodeFormula F) t a=matrix e s (level s (width F)) t a

end Lax641446.TowerValueWriters
