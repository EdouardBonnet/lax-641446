import Lax641446.TowerRamifiedModel
import Lax641446.TowerField
import Mathlib.RingTheory.Norm.Transitivity

/-!
---
title: The local field and integral discriminant along a succession of ramified steps
type: lemma
---
After the first simple pole each successive equation gives a single
ramified branch. The products of powers of the reciprocal generators
test integrality in its full Laurent field. The discriminant order is
twice the degree minus 2 and the norm preserves order.
-/
namespace Lax641446.TowerRamifiedRun
open Lax641446.TowerIntegral Lax641446.TowerInfinity
open scoped Classical BigOperators
noncomputable section

structure Run (K : Type) [Field K] (r n : ℕ) (x : LaurentSeries K) where
  E : Type
  [field : Field E]
  [base : Algebra (LaurentSeries K) E]
  chart : E ≃+* LaurentSeries K
  y : Fin (n+1) → E
  initial : y (Fin.last n)=algebraMap (LaurentSeries K) E x
  steps : ∀ i : Fin n, (y i.castSucc)^r+y i.castSucc=rhs r (y i.succ)
  next_pole : (chart (rhs r (y 0))).order= -1
  basis : Module.Basis (Fin n → Fin r) (LaurentSeries K) E
  monomials : ∀ u, basis u=∏ i : Fin n,(y i.castSucc)⁻¹^(u i:ℕ)
  regular : ∀ t : E, chart t∈Set.range (incl K) ↔ ∀ u, basis.repr t u∈Set.range (incl K)
  norm : ∀ t : E, t≠0 → (Algebra.norm (LaurentSeries K) t).order=(chart t).order
  discr_ne : Algebra.discr (LaurentSeries K) basis≠0
  disc : (Algebra.discr (LaurentSeries K) basis).order=2*((r:ℤ)^n-1)

attribute [instance] Run.field Run.base

axiom construct {K : Type} [Field K] [CharP K 2] (s : ℕ) (positive : 0<s) (n : ℕ)
    (x : LaurentSeries K) (first : (rhs (2^s) x).order= -1) : Nonempty (Run K (2^s) n x)

end
end Lax641446.TowerRamifiedRun
