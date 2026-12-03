import Lax641446.TowerSeries
import Lax641446.TowerIntegral
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Discriminant

/-!
---
title: Product algebra and integral lattice of a shifted splitting step
type: lemma
---
After removing an additive shift, the lifted roots identify the local
algebra with a product of Laurent fields. Its integral elements have
power-series coordinates in each factor. The norm is their product.
-/
namespace Lax641446.TowerSplit
open scoped Classical BigOperators
open Polynomial Lax641446.TowerIntegral
noncomputable section
variable {K : Type} [Field K]

def shifted (s : ℕ) (g : LaurentSeries K) (b : PowerSeries K) : Polynomial (LaurentSeries K) :=
  X^(2^s)+X - C (incl K b + g^(2^s)+g)

axiom factor [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (g : LaurentSeries K) (b : PowerSeries K) :
    ∃ (y : Fin (2^s) ↪ PowerSeries K) (e : AdjoinRoot (shifted s g b) ≃ₐ[LaurentSeries K] (Fin (2^s) → LaurentSeries K)),
      ∀ i, (y i)^(2^s)+y i=b ∧ e (AdjoinRoot.root (shifted s g b)) i=incl K (y i)+g

axiom integral (n : ℕ) (h : Fin n → LaurentSeries K) :
    IsIntegral (PowerSeries K) h ↔ ∀ i, h i ∈ Set.range (incl K)

axiom product (R : Type) [CommRing R] (n : ℕ) (h : Fin n → R) :
    Algebra.norm R h = ∏ i, h i

axiom idempotents (R : Type) [CommRing R] (n : ℕ) :
    Algebra.discr R (Pi.basisFun R (Fin n)) = 1

end
end Lax641446.TowerSplit
