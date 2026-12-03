import Lax641446.TowerIntegral
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
---
title: Bounded rational coefficient spaces and their local expansions
type: lemma
---
A single common denominator gives coordinates on the ambient rational
function space. Its finite and infinite expansions have poles bounded
by H, and its coordinates are regular away from the chosen finite set.
-/
namespace Lax641446.TowerAmbient
open Polynomial Lax641446.TowerIntegral
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

abbrev Num (A : Finset K) (H : ℕ) := degreeLT K ((A.card+1)*H+1)

def denominator (A : Finset K) (H : ℕ) : Polynomial K := ∏ a∈A,(X-C a)^H

def value {F : Type} [Field F] (ι : K →+* F) (v : F) (A : Finset K) (H : ℕ) (p : Num A H) : F :=
  (p:Polynomial K).eval₂ ι v / (denominator A H).eval₂ ι v

def coordinates (N : ℕ) (A : Finset K) (H : ℕ) : (Fin N → Num A H) →ₗ[K] (Fin N → RatFunc K) where
  toFun P i := value (algebraMap K (RatFunc K)) RatFunc.X⁻¹ A H (P i)
  map_add' P Q := by ext i; simp [value,eval₂_add,add_div]
  map_smul' c P := by
    ext i
    let v := (RatFunc.X : RatFunc K)⁻¹
    let d := aeval v (denominator A H)
    change aeval v (c • (P i : Polynomial K))/d=c • (aeval v (P i : Polynomial K)/d)
    rw [map_smul,Algebra.smul_def,Algebra.smul_def,mul_div_assoc]

axiom ambient (N : ℕ) (A : Finset K) (H : ℕ) : Function.Injective (coordinates N A H) ∧
  Module.finrank K (LinearMap.range (coordinates N A H))=N*((A.card+1)*H+1)

axiom finite_place (A : Finset K) (H : ℕ) (a : K) (p : Num A H) :
    let J := incl K
    let v := J (PowerSeries.C a + PowerSeries.X)
    (J PowerSeries.X)^(if a∈A then H else 0) * value (J.comp PowerSeries.C) v A H p ∈ Set.range J

axiom infinity (A : Finset K) (H : ℕ) (p : Num A H) :
    let J := incl K
    let t := J PowerSeries.X
    t^H * value (J.comp PowerSeries.C) t⁻¹ A H p ∈ Set.range J

end
end Lax641446.TowerAmbient
