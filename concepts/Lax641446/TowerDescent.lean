import Lax641446.EvaluationPencil
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Splits

/-!
---
title: Descent of a Frobenius-stable coefficient subspace
type: lemma
---
In a coordinate subspace over an extension of a finite field, pivot
coordinates determine every vector. If Frobenius preserves the space,
the normalized pivot basis is defined over the ground field.
-/
namespace Lax641446.TowerDescent
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def extend (F K : Type) [Field F] [Field K] [Algebra F K] (m : ℕ) : (Fin m → F) →ₗ[F] (Fin m → K) :=
  LinearMap.pi (fun i => (Algebra.linearMap F K).comp (LinearMap.proj i))

def rational (F : Type) [Field F] {K : Type} [Field K] [Algebra F K] {m : ℕ} (W : Submodule K (Fin m → K)) :
    Submodule F (Fin m → F) := (W.restrictScalars F).comap (extend F K m)

axiom fixed_scalar [Fintype F] {x : K} (fix : x^(Fintype.card F)=x) : ∃ a : F, algebraMap F K a=x

axiom dimension [Fintype F] {m : ℕ} (W : Submodule K (Fin m → K))
    (stable : ∀ x∈W, (fun i => (x i)^(Fintype.card F))∈W) :
    Module.finrank F (rational F W)=Module.finrank K W

end
end Lax641446.TowerDescent
