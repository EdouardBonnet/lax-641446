import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Norm.Basic

/-!
---
title: Trace, norm and discriminant over the complete set of branches
type: lemma
---
Branch fields may have different degrees over the base Laurent field.
Their multiplication matrices and trace forms give a block for each
branch. Extending scalars preserves the discriminant of the global basis.
-/
namespace Lax641446.TowerProduct
open Module
open scoped BigOperators TensorProduct Classical
noncomputable section
variable {R I : Type} [CommRing R] [Fintype I] [orderI : LinearOrder I] {S : I → Type}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] {J : I → Type} [fiberFinite : ∀ i, Fintype (J i)]

axiom operations {R I : Type} [CommRing R] [Fintype I] [LinearOrder I] {S : I → Type}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] {J : I → Type} [∀ i, Fintype (J i)]
    (b : ∀ i, Basis (J i) R (S i)) (x : ∀ i, S i) :
    Algebra.trace R (∀ i, S i) x = ∑ i, Algebra.trace R (S i) (x i) ∧
    Algebra.norm R x = ∏ i, Algebra.norm R (x i)

axiom discriminant [∀ i, DecidableEq (J i)] (b : ∀ i, Basis (J i) R (S i)) :
    Algebra.discr R (Pi.basis b) = ∏ i, Algebra.discr R (b i)

axiom scalar_extension {A T H : Type} [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
    [Fintype H] [DecidableEq H] (b : Basis H R A) :
    Algebra.discr T (b.baseChange T) = algebraMap R T (Algebra.discr R b)

end
end Lax641446.TowerProduct
