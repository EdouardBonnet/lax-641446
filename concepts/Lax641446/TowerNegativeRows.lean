import Lax641446.TowerPolynomialData
import Lax641446.TowerPowerTest

/-!
---
title: A ground-field matrix for the vanishing of all negative coefficients
type: construction
---
The columns of one local rational coefficient share the product of their
denominators. Clearing it exposes ordinary polynomial coefficients,
one linear equation over the ground field for each forbidden exponent.
The row count and all matrix entries are computed from dense lists.
-/
namespace Lax641446.TowerNegativeRows
open Lax641446.TowerIntegral Lax641446.TowerPolynomialData Polynomial
open scoped BigOperators
variable {F k : Type} [Field F] [Field k] {m : ℕ}

def product (ps : List (Dense F)) := ps.foldr Dense.mul [1]

def denominator (a : Fin m → Fraction F) := product (List.ofFn fun j => (a j).den)

def column (a : Fin m → Fraction F) (j : Fin m) :=
  Dense.mul (a j).num (product (List.ofFn fun i => if i=j then [1] else (a i).den))

def count [DecidableEq F] (a : Fin m → Fraction F) (h : ℕ) := Dense.first (denominator a)-h

def entry (a : Fin m → Fraction F) (i : ℕ) (j : Fin m) := Dense.coeff (column a j) i

noncomputable def polyMap (φ : F →+* k) : Polynomial F →+* LaurentSeries k :=
  (incl k).comp (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom φ))

noncomputable def atParameter (φ : F →+* k) : RatFunc F →+* LaurentSeries k :=
  IsFractionRing.lift (g:=polyMap φ)
    ((IsFractionRing.injective (PowerSeries k) (LaurentSeries k)).comp
      ((Polynomial.coe_injective k).comp (Polynomial.map_injective φ φ.injective)))

axiom equations [DecidableEq F] (φ : F →+* k) (a : Fin m → Fraction F)
    (valid : ∀ j,(a j).valid) (c : Fin m → F) (h : ℕ) :
    (incl k PowerSeries.X)^h*atParameter φ (∑ j,RatFunc.C (c j)*(a j).value)∈Set.range (incl k) ↔
      ∀ i : Fin (count a h), ∑ j, c j*entry a i j=0

axiom row_bound [DecidableEq F] (a : Fin m → Fraction F) (h ℓ : ℕ)
    (sizes : ∀ j,(a j).den.length≤ℓ) : count a h≤1+m*ℓ

end Lax641446.TowerNegativeRows
