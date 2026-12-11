import Lax641446.TowerInfinity

/-!
---
title: Uniform order bounds along an additive tower branch
type: lemma
---
A Laurent generator of nonzero order has unequal orders in its two
additive terms. At order zero, the reciprocal equation exchanges the
orders of the two sides up to sign. Each step can therefore increase
the absolute order of its right side by at most a factor of r.
-/
namespace Lax641446.TowerOrderGrowth
open Lax641446.TowerInfinity
variable {K : Type} [Field K]

axiom step (r : ℕ) (large : 1<r) (x : LaurentSeries K) :
    |x.order| ≤ |(x^r+x).order| ∧ |(rhs r x).order| ≤ r*|(x^r+x).order|

axiom generators (r : ℕ) (large : 1<r) (n : ℕ) (y : Fin (n+1) → LaurentSeries K)
    (steps : ∀ i : Fin n, (y i.castSucc)^r+y i.castSucc=rhs r (y i.succ)) :
    ∀ i : Fin n, |(y i.castSucc).order| ≤ (r:ℤ)^n*|(rhs r (y (Fin.last n))).order|

axiom shifted [CharP K 2] (s : ℕ) (positive : 0<s) (n e : ℕ) (y : Fin (n+1) → LaurentSeries K)
    (steps : ∀ i : Fin n, (y i.castSucc)^(2^s)+y i.castSucc=rhs (2^s) (y i.succ))
    (initial : |(rhs (2^s) (y (Fin.last n))).order|≤((2^s:ℕ):ℤ)*e)
    (c : LaurentSeries K) (fixed : c^(2^s)=c) (i : Fin n) :
    |(y i.castSucc-c).order|≤((2^s:ℕ):ℤ)^n*e

end Lax641446.TowerOrderGrowth
