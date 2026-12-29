import Lax641446.CompanionMatrices

/-!
---
title: Polynomial-time construction of tower companion stages
type: construction
---
Keep the next right side, its reciprocal and the generator matrices.
The least significant digit gives the new block coordinate. Dropping
that digit retrieves the two indices in the preceding stage.
-/
namespace Lax641446.CompanionStages
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TowerCompanion
open Lax641446.TowerPolynomialData Lax641446.CompanionMatrices

def matrices {r n : ℕ} (P : Stage r n) : Fin (n+2) → Entries r n :=
  Fin.cons P.next (Fin.cons P.nextInv P.generator)

axiom stages {α K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (r : ℕ) (hr : 2≤r) (L n : α → ℕ)
    (b : α → Fraction K) (hL : Polytime c unary L) (hn : Polytime c unary n)
    (hN : Polytime c unary (fun x => r^(n x))) (hb : Lax641446.DenseWriters.Read e c L b) :
    Lax641446.FractionArrays.Read e c L (fun x => (n x+2)*r^(n x)*r^(n x))
      (fun x => pack (b x) (matrices (build r (n x))))

end Lax641446.CompanionStages
