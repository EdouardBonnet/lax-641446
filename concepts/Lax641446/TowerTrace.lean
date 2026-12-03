import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Transitivity

/-!
---
title: Trace determinants under composition of finite free algebras
type: lemma
---
The discriminant of a composed basis is the base discriminant raised to
the relative rank, times the norm of the relative discriminant. The
identity also applies to the finite products appearing in a split branch.
-/
namespace Lax641446.TowerTrace
open scoped Classical
noncomputable section
variable {R S T I J : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

axiom composition (b : Module.Basis I R S) (c : Module.Basis J S T) :
    Algebra.discr R (b.smulTower' c) = (Algebra.discr R b)^(Fintype.card J) * Algebra.norm R (Algebra.discr S c)

axiom additive {F : Type} [Field F] [CharP F 2] (s : ℕ) (positive : 0<s) (u : F)
    (irr : Irreducible ((Polynomial.X ^ (2^s)) + Polynomial.X - Polynomial.C u)) :
    Algebra.discr F (AdjoinRoot.powerBasis irr.ne_zero).basis = 1

end
end Lax641446.TowerTrace
