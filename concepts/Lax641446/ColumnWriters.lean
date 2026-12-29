import Lax641446.CompanionStages
import Lax641446.TowerValueWriters

/-!
---
title: Computing the local fractions of every packed tower column
type: construction
---
At a fixed exceptional place read the monomial indices by their
base-r digits. Form the generator product, perform the prescribed
number of Frobenius steps, and extract the column at the unit
monomial. Multiply by the powered scale factor at the same place.
-/
namespace Lax641446.ColumnWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerCompanion
open Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix

axiom columns_fp {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (r : ℕ) (hr : 2≤r) (L n : α → ℕ) (u : Option K)
    (j : ∀ x, Index r (n x)) (hL : Polytime c unary L) (hn : Polytime c unary n)
    (hN : Polytime c unary (fun x => r^(n x))) (hH : Polytime c unary (fun x => bound r (n x)))
    (hl : Polytime c unary (fun x => steps r (n x) q))
    (hQ : Polytime c unary (fun x => q^(steps r (n x) q)))
    (hj : Polytime c unary (fun x => (finFunctionFinEquiv (j x)).val)) :
    Lax641446.FractionArrays.Read e c L (fun x => dimension r (n x))
      (fun x => columns (by omega : 0<r) q (bound r (n x)) (width r (bound r (n x))) u (j x))

end Lax641446.ColumnWriters
