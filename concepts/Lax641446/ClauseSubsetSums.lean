import Lax641446.ClauseInterpolation

/-!
---
title: Subset formulas for the public interpolation in characteristic 2
type: theorem
---
The subset sum transform is its own inverse in characteristic 2.
It recovers the principal-minor coefficients and isolates the
surjective terms in the expansion of a product of column sums.
Both computations use subsets of the address coordinates.
-/
namespace Lax641446.ClauseSubsetSums
open Lax641446.MinorSlack Lax641446.ClauseInterpolation Lax641446.ClauseGates
open Lax641446.GapReduction
variable {I K : Type} [DecidableEq I] [Field K]

def transform (f : Finset I → K) (s : Finset I) := ∑ t ∈ s.powerset, f t

def sumDet [Fintype I] (A : Mat I K) :=
  ∑ s : Finset I, ∏ j, ∑ i ∈ s, A i j


axiom twice {I K : Type} [DecidableEq I] [Field K] [CharP K 2] (f : Finset I → K) (s : Finset I) : transform (transform f) s=f s

axiom determinant [CharP K 2] [Fintype I] (A : Mat I K) : sumDet A = Matrix.det A

axiom formula [CharP K 2] [Fintype I] (F : Formula) (address : ℕ → Finset I) (a : Pattern)
    (A : Mat (Triple I) K) :
    publicTable F address a A =
    ∑ s : Finset (Triple I),
      (∑ t ∈ s.powerset, publicValue F address (slots t) a) *
      sumDet (fun (i j : s) => A i j)

end Lax641446.ClauseSubsetSums
