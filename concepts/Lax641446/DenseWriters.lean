import Lax641446.ArrayWriters
import Lax641446.TowerPolynomialData

/-!
---
title: Reading low coefficients of polynomial fractions
type: construction
---
For each fraction keep the numerator and denominator through
the requested precision. A coefficient of a product uses only
coefficients of the inputs of at most the same degree. Thus a
single precision suffices for all intermediate computations.
-/
namespace Lax641446.DenseWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.ArrayWriters
open Lax641446.TowerPolynomialData

def Read {α K : Type} [Field K] {q : ℕ} (e : Fin q ≃ K) (c : α → BitString) (L : α → ℕ)
    (a : α → Fraction K) :=
  Cells e c (fun _ => 2) L (fun x i => Dense.coeff (if i=0 then (a x).num else (a x).den))

axiom arithmetic {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L : α → ℕ) (a b : α → Fraction K)
    (ha : Read e c L a) (hb : Read e c L b) :
    Read e c L (fun x => (a x).add (b x)) ∧ Read e c L (fun x => (a x).mul (b x)) ∧
    Read e c L (fun x => (a x).neg) ∧ Read e c L (fun x => (a x).inv)

axiom power {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (L k : α → ℕ) (a : α → Fraction K)
    (hL : Polytime c unary L) (hk : Polytime c unary k) (ha : Read e c L a) :
    Read e c L (fun x => (a x).pow (k x))

end Lax641446.DenseWriters
