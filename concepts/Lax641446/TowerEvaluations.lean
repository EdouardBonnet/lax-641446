import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
---
title: Identifying a split fiber from its evaluations
type: lemma
---
A family of distinct evaluations into a field splits the scalar
extension completely when the family has as many elements as a basis.
The splitting map agrees with each evaluation on the original algebra.
-/
namespace Lax641446.TowerEvaluations
open Module
open scoped TensorProduct
noncomputable section

axiom split {R T A I J : Type} [Field R] [Field T] [CommRing A] [Algebra R A] [Algebra R T]
    [Fintype I] [Fintype J] (b : Basis I R A) (φ : J → A →ₐ[R] T)
    (apart : Function.Injective φ) (size : Fintype.card I=Fintype.card J) :
    ∃ e : T ⊗[R] A ≃ₐ[T] (J → T), ∀ a i, e (1 ⊗ₜ[R] a) i = φ i a

end
end Lax641446.TowerEvaluations
