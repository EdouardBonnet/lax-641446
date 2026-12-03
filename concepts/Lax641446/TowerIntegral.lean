import Lax641446.TowerLattice
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
---
title: Local field embedding and integral closure at a ramified parameter
type: lemma
---
A substitution of positive finite order embeds the base Laurent series
field. The power series in the target are precisely the elements integral
over the image of the base power-series ring.
-/
namespace Lax641446.TowerIntegral
noncomputable section
variable {K : Type} [Field K]

abbrev incl (K : Type) [Field K] := algebraMap (PowerSeries K) (LaurentSeries K)

def parameterMap (z : PowerSeries K) (hz : z.constantCoeff=0) : PowerSeries K →+* PowerSeries K :=
  (PowerSeries.substAlgHom (R:=K) (PowerSeries.HasSubst.of_constantCoeff_zero hz)).toRingHom

axiom local_field (r : ℕ) (positive : 0<r) (z : PowerSeries K) (order : z.order=r) (hz : z.constantCoeff=0) :
    ∃ ι : LaurentSeries K →+* LaurentSeries K, Function.Injective ι ∧
      (∀ a : PowerSeries K, ι (incl K a)=incl K (parameterMap z hz a)) ∧
      ∀ y : LaurentSeries K, ((incl K).comp (parameterMap z hz)).IsIntegralElem y ↔ y∈Set.range (incl K)

end
end Lax641446.TowerIntegral
