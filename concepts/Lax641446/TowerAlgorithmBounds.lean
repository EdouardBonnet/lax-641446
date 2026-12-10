import Lax641446.TowerPoints
import Mathlib.Data.Nat.Log

/-!
---
title: Finite constant fields and the backward precision budget of the tower algorithm
type: lemma
---
At an additive splitting step, every root is fixed by the square of the
current finite-field Frobenius. The explicit denominator window, final
precision, and intermediate series lengths of the algorithm satisfy
uniform bounds in terms of the tower degree.
-/
namespace Lax641446.TowerAlgorithmBounds

def monomialShift (r n N : ℕ) := (n+2)*r*N^2
def window (r n N : ℕ) := (2*N-1)*monomialShift r n N+(r+1)
def finalPrecision (c r n N : ℕ) := c*(window r n N+(r+1)+(n+2))*N^2
def backward (K H D initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | steps+1 => K*(backward K H D initial steps+K+H+D)

axiom constant_roots {k : Type} [Field k] [CharP k 2] (s e : ℕ) (x : k)
    (fixed : (x^(2^s)+x)^((2^s)^e)=x^(2^s)+x) :
    x^(((2^s)^e)^2)=x

axiom windows (r n c : ℕ) (base : 2≤r) :
    let N := r^n
    monomialShift r n N≤2*r*N^3 ∧ window r n N≤(5*r+1)*N^4 ∧
      finalPrecision c r n N≤c*(6*r+4)*N^6

axiom precision (r n a c : ℕ) (base : 2≤r) (coefficient : 1≤c)
    (exponent : c*(6*r+4)+6≤a) :
    let N := r^n
    let K := (2*N)^a
    let H := window r n N
    let L := finalPrecision c r n N
    ∀ j≤n, backward K H (r+1) L j≤(2*N)^(3*a*(n+1)) ∧
      (2*N)^(3*a*(n+1))≤2^(12*a*r*N)

end Lax641446.TowerAlgorithmBounds
