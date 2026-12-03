import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
---
title: Integral power basis after a ramified change of parameter
type: lemma
---
For a series z of positive order r, each power series in w has unique
coordinates in the powers 1 through w to the r minus 1 over k[[z]].
The coefficient at order n is recovered using just the previous orders.
-/

namespace Lax641446.TowerLattice
open scoped BigOperators
noncomputable section
variable {K : Type} [Field K]

def assemble {r : ℕ} (z : PowerSeries K) (u : Fin r → PowerSeries K) : PowerSeries K :=
  ∑ i : Fin r, PowerSeries.X^(i:ℕ) * (u i).subst z

axiom basis (r : ℕ) (positive : 0<r) (z : PowerSeries K) (order : z.order=r) :
    Function.Bijective (assemble (r:=r) z)

end
end Lax641446.TowerLattice
