import Lax641446.TowerMonomialBounds
import Lax641446.TowerJets
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic

/-!
---
title: Testing local integrality by the rational coordinates of one power
type: lemma
---
A power larger than the clearance times the total tower degree detects
any negative integral branch order, even after the common denominator
is applied. Thus local integrality can be tested on the monomial
coefficients of a single power. Over a finite constant field one may
choose a power of the field size to obtain linear conditions.
-/
namespace Lax641446.TowerPowerTest
open Module Lax641446.TowerField Lax641446.TowerLocalBasis
open Lax641446.TowerIntegral Lax641446.TowerCoordinateBounds Lax641446.TowerMonomialBounds
open scoped TensorProduct
open Polynomial
variable {K : Type} [Field K]

noncomputable def polynomialPair (u : Option K) (f : RatFunc K) : Polynomial K × Polynomial K :=
  match u with
  | none => (f.num,f.denom)
  | some a =>
    let g := Lax641446.TowerParameter.reciprocal K f
    (taylor a g.num,taylor a g.denom)

def passes (u : Option K) (f : RatFunc K) (h : ℕ) : Prop :=
  let p := polynomialPair u f
  p.1=0 ∨ p.2.natTrailingDegree≤h+p.1.natTrailingDegree

axiom cleared (u : Option K) (f : RatFunc K) (h : ℕ) :
    (incl K PowerSeries.X)^h*place K u f∈Set.range (incl K) ↔ passes u f h

def powerIndex (q M : ℕ) := Nat.log q (M+1)+1

axiom linear_power (F E : Type) [Field F] [Fintype F] [CommRing E] [Algebra F E] (M : ℕ) :
    let q := Fintype.card F
    let Q := q^(powerIndex q M)
    M<Q ∧ Q≤q*(M+1) ∧ ∃ g : E →ₗ[F] E, ∀ x, g x=x^Q

axiom unscale [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a)
    (S Q : ℕ) (large : (2^s)^n*S<Q) :
    letI := (place K u).toAlgebra
    ∀ y : LaurentSeries K ⊗[RatFunc K] L.F,
      regular (K:=K) ((incl K PowerSeries.X)^S • y^Q) → regular (K:=K) y

axiom criterion [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a) (Q : ℕ) :
    letI := (place K u).toAlgebra
    let r := 2^s
    let N := r^n
    let B := exponent r n
    let H := (N-1)*B
    let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering r n)
    N*(H+B)<Q → ∀ y, regular (K:=K) y ↔ within b H (y^Q)

axiom rational_coordinates [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a)
    (d Q : ℕ) (x : L.F) :
    let r := 2^s
    let N := r^n
    let B := exponent r n
    let H := (N-1)*B
    N*(H+B)<Q → (Lax641446.TowerJets.regularAt L u d x ↔ ∀ j,
      (incl K PowerSeries.X)^(H+d*Q)*place K u (L.basis.repr (x^Q) j) ∈ Set.range (incl K))

axiom polynomial_test [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ) (L : Level K (2^s) n)
    (liftable : AllowsEvaluation L) (u : Option K) (bad : ∀ a, u=some a → a^(2^s)=a)
    (d Q : ℕ) (x : L.F) :
    let r := 2^s
    let N := r^n
    let B := exponent r n
    let H := (N-1)*B
    N*(H+B)<Q → (Lax641446.TowerJets.regularAt L u d x ↔ ∀ j,
      passes u (L.basis.repr (x^Q) j) (H+d*Q))

end Lax641446.TowerPowerTest
