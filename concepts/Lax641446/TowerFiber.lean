import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
---
title: Products of all branch algebras and base change of the norm
type: lemma
---
After scalar extension, adjoining a root over a finite product of
branch fields amounts to adjoining its projected equation at each
branch. The norm of a global element extends to the norm in this algebra.
-/
namespace Lax641446.TowerFiber
open Polynomial TensorProduct
open scoped TensorProduct
noncomputable section

def component {I : Type} (S : I → Type) [∀ i, CommRing (S i)] (p : Polynomial (∀ i, S i)) (i : I) :=
  p.map (Pi.evalRingHom S i)

axiom factors (T : Type) [CommRing T] {I : Type} [Finite I] (S : I → Type) [∀ i, CommRing (S i)]
    [∀ i, Algebra T (S i)] (p : Polynomial (∀ i, S i)) :
    ∃ e : AdjoinRoot p ≃ₐ[T] (∀ i, AdjoinRoot (component S p i)),
      (∀ i, e (AdjoinRoot.root p) i=AdjoinRoot.root (component S p i)) ∧
      ∀ (a : ∀ i, S i) i, e (AdjoinRoot.of p a) i=AdjoinRoot.of (component S p i) (a i)

axiom extend {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    {I : Type} [Finite I] (A : I → Type) [∀ i, CommRing (A i)] [∀ i, Algebra T (A i)]
    (base : T ⊗[R] S ≃ₐ[T] (∀ i, A i)) (p : Polynomial S) :
    let q := (p.map (Algebra.TensorProduct.includeRight (A:=T) (R:=R)).toRingHom).map base.toRingHom
    ∃ e : T ⊗[R] AdjoinRoot p ≃ₐ[T] (∀ i, AdjoinRoot (component A q i)),
      (∀ i, e (1 ⊗ₜ[R] AdjoinRoot.root p) i=AdjoinRoot.root (component A q i)) ∧
      ∀ (c : S) i, e (1 ⊗ₜ[R] AdjoinRoot.of p c) i=AdjoinRoot.of (component A q i) (base (1 ⊗ₜ[R] c) i)

axiom norm {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Module.Free R S] [Module.Finite R S] (x : S) :
    Algebra.norm T (1 ⊗ₜ[R] x : T ⊗[R] S)=algebraMap R T (Algebra.norm R x)

end
end Lax641446.TowerFiber
