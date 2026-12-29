import Lax641446.TowerNegativeRows

/-!
---
title: Rational columns in the finite and infinite charts
type: construction
---
A column represents one numerator coefficient of one monomial.
It includes the Frobenius power of the common rational factor.
All its local coordinates are computed by polynomial lists over
the ground field, with the same ordering at every place.
-/
namespace Lax641446.TowerPowerColumns
open Lax641446.TowerCompanion Lax641446.TowerPolynomialData Lax641446.TowerField
open Lax641446.TowerNegativeRows Lax641446.TowerLocalBasis
variable {F K : Type} [Field F] [Field K] {r n : ℕ}

def variableAt : Option F → Fraction F
  | none => ⟨[1],[0,1]⟩
  | some a => ⟨[a,1],[1]⟩

def start (r : ℕ) (x : Fraction F) := ((x.inv.pow r).add x.inv).inv

def factor (r H e : ℕ) (x : Fraction F) :=
  (x.pow e).mul (((x.pow r).add x.neg).pow H).inv

def column (pos : 0<r) (q l H e : ℕ) (u : Option F) (j i : Index r n) : Fraction F :=
  let x := variableAt u
  let a := start r x
  ((factor r H e x).pow (q^l)).mul (Fraction.run a a.inv
    (Lax641446.TowerCompanionPowers.coefficient pos q l j i))

noncomputable def scale (K : Type) [Field K] (r H e : ℕ) : RatFunc K :=
  let x := (RatFunc.X : RatFunc K)⁻¹
  x^e / (x^r-x)^H

axiom local_column (φ : F →+* K) (r : ℕ) (large : 1<r) (n : ℕ) (L : Level K r n)
    (q l H e : ℕ) (u : Option F) (j i : Index r n) :
    let a := column (by omega : 0<r) q l H e u j i
    a.valid ∧ atParameter φ a.value = place K (u.map φ)
      ((scale K r H e)^(q^l) * L.basis.repr ((L.basis i)^(q^l)) j)

end Lax641446.TowerPowerColumns
