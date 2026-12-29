import Lax641446.DenseWriters

/-!
---
title: Bounded iteration with a varying number of polynomial fractions
type: construction
---
Each fraction occupies two consecutive rows. The active length
may change at every step. All other entries in the rectangle are
zero. Each step only accesses coefficients inside the precision
window and inside the active part of the array.
-/
namespace Lax641446.FractionArrays
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.ArrayWriters
open Lax641446.MatrixIteration Lax641446.TowerPolynomialData

def array {K : Type} [Field K] {n : ℕ} (a : Fin n → Fraction K) : Grid K := fun i j =>
  if h : i/2<n then
    let v := a ⟨i/2,h⟩
    Dense.coeff (if i%2=0 then v.num else v.den) j
  else 0

def Read {α K : Type} [Field K] {q : ℕ} (e : Fin q ≃ K) (c : α → BitString)
    (L n : α → ℕ) (a : ∀ x, Fin (n x) → Fraction K) :=
  Cells e c (fun x => n x*2) L (fun x => array (a x))

axiom multiply {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L n : α → ℕ) (a : ∀ x, Fin (n x) → Fraction K)
    (hL : Polytime c unary L) (hn : Polytime c unary n) (ha : Read e c L n a) :
    Lax641446.DenseWriters.Read e c L
      (fun x => (List.ofFn (a x)).foldr Fraction.mul (Fraction.natural [1]))

end Lax641446.FractionArrays
