import Lax641446.TowerRamification
import Lax641446.TowerLattice
import Mathlib.LinearAlgebra.Basis.Defs

/-!
---
title: A ramified branch with compatible integral coordinates, norm and discriminant
type: lemma
---
Over a lower branch in Laurent coordinates, a simple pole produces a
single extension with the reciprocal generator as uniformizer. The
same relative basis tests integrality and computes the discriminant.
-/
namespace Lax641446.TowerRamifiedModel
open Lax641446.TowerIntegral
open scoped Classical
noncomputable section

structure Extension (K E : Type) [Field K] [Field E] (c : E ≃+* LaurentSeries K) (r : ℕ) (b : E) where
  T : Type
  [field : Field T]
  [base : Algebra E T]
  chart : T ≃+* LaurentSeries K
  generator : T
  equation : generator^r+generator=algebraMap E T b
  pole : chart generator=(incl K PowerSeries.X)⁻¹
  basis : Module.Basis (Fin r) E T
  powers : ∀ i, basis i=generator⁻¹^(i:ℕ)
  regular : ∀ t : T, chart t∈Set.range (incl K) ↔ ∀ i, c (basis.repr t i)∈Set.range (incl K)
  norm : ∀ t : T, t≠0 → (c (Algebra.norm E t)).order=(chart t).order
  disc : (c (Algebra.discr E basis)).order=(2*((r:ℤ)-1))
  substitution : ∃ (z : PowerSeries K) (hz : z.constantCoeff=0), z.order=r ∧
    ∀ f : PowerSeries K, chart (algebraMap E T (c.symm (incl K f)))=incl K (parameterMap z hz f)

attribute [instance] Extension.field Extension.base

axiom construct {K E : Type} [Field K] [Field E] [CharP K 2] (c : E ≃+* LaurentSeries K)
    (s : ℕ) (positive : 0<s) (b : E) (order : (c b).order= -1) : Nonempty (Extension K E c (2^s) b)

end
end Lax641446.TowerRamifiedModel
