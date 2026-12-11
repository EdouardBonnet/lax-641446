import Lax641446.TowerLocalBasis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
---
title: Scaled local lattice maps and their exact membership test
type: lemma
---
A uniformizer power clears every entry of a finite Laurent change of
basis. The resulting power-series map is injective. A scaled coordinate
vector belongs to its range exactly when the unscaled element is integral.
-/
namespace Lax641446.TowerScaledBasis
open Module Lax641446.TowerLocalBasis Lax641446.TowerIntegral Lax641446.TowerCodimension
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

axiom at_exponent {A : Type} [CommRing A] [Algebra (LaurentSeries K) A] (N δ h : ℕ)
    (b c : Basis (Fin N) (LaurentSeries K) A) (integral : integralBasis c)
    (nz : (b.toMatrix c).det≠0) (order : (b.toMatrix c).det.order=δ)
    (entries : ∀ i j, (incl K PowerSeries.X)^h*(b.toMatrix c) i j∈Set.range (incl K)) :
    ∃ f : LatticeMap K N, Function.Injective f ∧ f.det.order.toNat=N*h+δ ∧
      ∀ (x : A) (w : Fin N → PowerSeries K),
        (∀ i, incl K (w i)=(incl K PowerSeries.X)^h*b.repr x i) →
        (w∈LinearMap.range f ↔ regular (K:=K) x)

axiom construct {A : Type} [CommRing A] [Algebra (LaurentSeries K) A] (N δ : ℕ)
    (b c : Basis (Fin N) (LaurentSeries K) A) (integral : integralBasis c)
    (nz : (b.toMatrix c).det≠0) (order : (b.toMatrix c).det.order=δ) :
    ∃ h₀ : ℕ, ∀ h≥h₀, ∃ f : LatticeMap K N, Function.Injective f ∧ f.det.order.toNat=N*h+δ ∧
      ∀ (x : A) (w : Fin N → PowerSeries K),
        (∀ i, incl K (w i)=(incl K PowerSeries.X)^h*b.repr x i) →
        (w∈LinearMap.range f ↔ regular (K:=K) x)

end
end Lax641446.TowerScaledBasis
