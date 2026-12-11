import Lax641446.TowerOrderGrowth
import Lax641446.TowerCoordinateBounds

/-!
---
title: A common explicit denominator for the monomial basis at every exceptional place
type: lemma
---
In a branch of local degree e, the order of the initial right side
has absolute value at most re. The recurrence bounds the pole of each
generator by e times r to the power n+1. Each basis monomial has n
exponents below r, and the base uniformizer itself has order e.
-/
namespace Lax641446.TowerMonomialBounds
open Module Lax641446.TowerField Lax641446.TowerInfinity Lax641446.TowerIntegral Lax641446.TowerLocalBasis
open scoped BigOperators
variable {K : Type} [Field K]

def exponent (r n : ℕ) : ℕ := n*r*r^(n+1)

axiom branch (r : ℕ) (large : 1<r) (n e : ℕ) (t : LaurentSeries K) (ord : t.order=e)
    (y : Fin (n+1) → LaurentSeries K)
    (steps : ∀ i : Fin n, (y i.castSucc)^r+y i.castSucc=rhs r (y i.succ))
    (initial : |(rhs r (y (Fin.last n))).order|≤(r:ℤ)*e) (u : Fin n → Fin r) :
    t^(exponent r n)*(∏ j : Fin n, (y j.castSucc)^(u j:ℕ))∈Set.range (incl K)

axiom exceptional [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (a : Option K) (bad : ∀ z, a=some z → z^(2^s)=z) :
    letI := (place K a).toAlgebra
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
    ∀ i, regular (K:=K) ((incl K PowerSeries.X)^(exponent (2^s) n) • b i)

end Lax641446.TowerMonomialBounds
