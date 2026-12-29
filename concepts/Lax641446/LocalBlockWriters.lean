import Lax641446.ColumnWriters

/-!
---
title: Reading the equations in one local coefficient block
type: construction
---
Use a product of all denominators to find the first forbidden
exponents. For each column, multiply its numerator by all the
other denominators. The row index specifies which coefficient
of this product the equation uses.
-/
namespace Lax641446.LocalBlockWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerPolynomialData
open Lax641446.TowerNegativeRows Lax641446.ArrayWriters

axiom block {α K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L n h : α → ℕ) (a : ∀ x, Fin (n x) → Fraction K)
    (hL : Polytime c unary L) (hn : Polytime c unary n) (hh : Polytime c unary h)
    (ha : Lax641446.FractionArrays.Read e c L n a)
    (valid : ∀ x i, (a x i).valid) (room : ∀ x, Dense.first (denominator (a x))<L x) :
    Polytime c unary (fun x => count (a x) (h x)) ∧
    Cells e c (fun x => count (a x) (h x)) n (fun x i j =>
      if hj : j<n x then entry (a x) i ⟨j,hj⟩ else 0)

end Lax641446.LocalBlockWriters
