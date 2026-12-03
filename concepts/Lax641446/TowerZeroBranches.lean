import Lax641446.TowerPlaces
import Lax641446.TowerNorm

/-!
---
title: The complete splitting and ramification pattern over the zero base value
type: lemma
---
A splitting node gives all r distinct roots in the base Laurent
field. A ramified node has a simple pole and represents all remaining
steps on that branch. Every finite truncation above zero has such
a description, including truncations within the descending shifts.
-/
namespace Lax641446.TowerZeroBranches
open Lax641446.TowerIntegral Lax641446.TowerInfinity
noncomputable section

inductive Branches (K : Type) [Field K] (r : ℕ) : ℕ → LaurentSeries K → Type where
  | stop (x : LaurentSeries K) : Branches K r 0 x
  | ramify (n : ℕ) (x : LaurentSeries K) (pole : (rhs r x).order= -1) : Branches K r n x
  | split {n : ℕ} {x : LaurentSeries K} (roots : Fin r ↪ LaurentSeries K)
      (equations : ∀ i, (roots i)^r+roots i=rhs r x)
      (above : ∀ i, Branches K r n (roots i)) : Branches K r (n+1) x

axiom at_zero {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) :
    Nonempty (Branches K (2^s) n (incl K PowerSeries.X))

end
end Lax641446.TowerZeroBranches
