import Lax641446.TowerCompanionPowers

/-!
---
title: Dense polynomial arithmetic for evaluating the pencil coefficient expressions
type: construction
---
Coefficients are listed in increasing degree. Rational arithmetic uses
a numerator and a nonzero denominator. No gcd or polynomial division is
needed to evaluate the expressions from the companion construction.
-/
namespace Lax641446.TowerPolynomialData
open Polynomial Lax641446.TowerCompanion

abbrev Dense (F : Type) := List F

namespace Dense
variable {F : Type}

def add [Add F] : Dense F → Dense F → Dense F
  | [],b => b
  | a,[] => a
  | c::a,d::b => (c+d)::add a b

def neg [Neg F] (a : Dense F) : Dense F := a.map (-·)

def mul [Zero F] [Add F] [Mul F] : Dense F → Dense F → Dense F
  | [],_ => []
  | c::a,b => add (b.map (c*·)) (0::mul a b)

def pow [Zero F] [One F] [Add F] [Mul F] (a : Dense F) : ℕ → Dense F
  | 0 => [1]
  | n+1 => mul (pow a n) a

def coeff [Zero F] (p : Dense F) (n : ℕ) : F := p[n]?.getD 0

def first [Zero F] [DecidableEq F] (p : Dense F) : ℕ := p.findIdx (fun c => decide (c≠0))

noncomputable def poly [CommRing F] : Dense F → Polynomial F
  | [] => 0
  | c::p => C c + X*poly p

end Dense

structure Fraction (F : Type) where
  num : Dense F
  den : Dense F
  deriving Repr

namespace Fraction
variable {F : Type} [Field F]

def natural (p : Dense F) : Fraction F := ⟨p,[1]⟩
def add (a b : Fraction F) : Fraction F :=
  ⟨Dense.add (Dense.mul a.num b.den) (Dense.mul b.num a.den),Dense.mul a.den b.den⟩
def neg (a : Fraction F) : Fraction F := ⟨Dense.neg a.num,a.den⟩
def mul (a b : Fraction F) : Fraction F := ⟨Dense.mul a.num b.num,Dense.mul a.den b.den⟩
def pow (a : Fraction F) (k : ℕ) : Fraction F := ⟨Dense.pow a.num k,Dense.pow a.den k⟩
def inv (a : Fraction F) : Fraction F := ⟨a.den,a.num⟩

def run (a b : Fraction F) : Term → Fraction F
  | .zero => natural []
  | .one => natural [1]
  | .first => a
  | .reciprocal => b
  | .add p q => add (run a b p) (run a b q)
  | .neg p => neg (run a b p)
  | .mul p q => mul (run a b p) (run a b q)

def valid (a : Fraction F) : Prop := Dense.poly a.den≠0

noncomputable def value (a : Fraction F) : RatFunc F :=
  algebraMap (Polynomial F) (RatFunc F) (Dense.poly a.num) /
    algebraMap (Polynomial F) (RatFunc F) (Dense.poly a.den)

def height (a : Fraction F) := max a.num.length a.den.length

end Fraction

axiom coefficient {F : Type} [Field F] (p : Dense F) (k : ℕ) :
  (Dense.poly p).coeff k=Dense.coeff p k

axiom first_degree {F : Type} [Field F] [DecidableEq F] (p : Dense F) (nonzero : Dense.poly p≠0) :
  Dense.first p=(Dense.poly p).natTrailingDegree

axiom evaluate {F : Type} [Field F] (a b : Fraction F) (A : a.valid) (B : b.valid) (t : Term) :
  (Fraction.run a b t).valid ∧ (Fraction.run a b t).value=Term.value a.value b.value t

axiom height {F : Type} [Field F] (a b : Fraction F) (t : Term) :
  (Fraction.run a b t).height≤t.size*max 1 (max a.height b.height)

end Lax641446.TowerPolynomialData
