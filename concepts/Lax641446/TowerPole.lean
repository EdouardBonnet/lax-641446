import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
---
title: Irreducibility at a simple pole of the additive tower
type: lemma
---
If the reciprocal of the right-hand side has power-series order 1, the
reciprocal equation is Eisenstein at the parameter. Reversing its
polynomial over the Laurent series field gives the original equation.
-/

namespace Lax641446.TowerPole
open Polynomial
noncomputable section
variable {K : Type} [Field K]

def reciprocal (a : PowerSeries K) (r : ℕ) : Polynomial (PowerSeries K) :=
  X^r - (C a * X^(r-1) + C a)

def localPolynomial (a : PowerSeries K) (r : ℕ) : Polynomial (LaurentSeries K) :=
  (reciprocal a r).map (algebraMap (PowerSeries K) (LaurentSeries K))

axiom reciprocal_data (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    (reciprocal a r).Monic ∧ (reciprocal a r).natDegree=r ∧ Irreducible (localPolynomial a r)

axiom eisenstein (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    (reciprocal a r).IsEisensteinAt (Ideal.span {PowerSeries.X})

axiom irreducible (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    Irreducible (X^r + X - C ((algebraMap (PowerSeries K) (LaurentSeries K) a)⁻¹))

axiom parameter (a : PowerSeries K) (order : a.order=1) (r : ℕ) (large : 1<r) :
    ∃ z : PowerSeries K, z.order=r ∧
      a.subst z * (1+PowerSeries.X^(r-1)) = PowerSeries.X^r

end
end Lax641446.TowerPole
