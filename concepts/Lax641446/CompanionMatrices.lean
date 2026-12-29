import Lax641446.FractionArrays

/-!
---
title: Polynomial-time operations on matrices of companion expressions
type: construction
---
Number the monomial coordinates by base-r digits. Store the low
coefficients of both parts of each rational matrix entry. Each dot
product uses the prescribed right-associated addition of fractions.
-/
namespace Lax641446.CompanionMatrices
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerCompanion
open Lax641446.TowerPolynomialData

def pack {K : Type} [Field K] {r n h : ℕ} (b : Fraction K) (A : Fin h → Entries r n)
    (p : Fin (h*r^n*r^n)) :=
  let t := finProdFinEquiv.symm p
  let s := finProdFinEquiv.symm t.1
  Fraction.run b b.inv (A s.1 (finFunctionFinEquiv.symm s.2) (finFunctionFinEquiv.symm t.2))

def Read {α K : Type} [Field K] {q : ℕ} (e : Fin q ≃ K) (c : α → BitString)
    (r : ℕ) (L n : α → ℕ) (b : α → Fraction K) (A : ∀ x, Entries r (n x)) :=
  Lax641446.FractionArrays.Read e c L (fun x => 1*r^(n x)*r^(n x))
    (fun x => pack (h:=1) (b x) (fun _ => A x))

axiom powers {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (r : ℕ) (L n k : α → ℕ)
    (b : α → Fraction K) (A : ∀ x, Entries r (n x))
    (hL : Polytime c unary L) (hn : Polytime c unary (fun x => r^(n x)))
    (hk : Polytime c unary k) (ha : Read e c r L n b A) :
    Read e c r L n b (fun x => power (A x) (k x))

end Lax641446.CompanionMatrices
