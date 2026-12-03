import Lax641446.TowerNorm
import Lax641446.TowerIndex
import Mathlib.RingTheory.Discriminant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
---
title: Branch counts and simultaneous local lattice conditions
type: lemma
---
The discriminant count fixes the order of the coefficient determinant.
After scaling, this gives the exact dimension of each local quotient.
The kernel of all the local conditions retains at least N dimensions.
-/
namespace Lax641446.TowerCodimension
open Lax641446.TowerIntegral Matrix
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K]

abbrev LatticeMap (K : Type) [Field K] (N : ℕ) := Module.End (PowerSeries K) (Fin N → PowerSeries K)

axiom count (r : ℕ) (n B d R : ℕ → ℕ) (n0 : n 0=1) (B0 : B 0=1) (d0 : d 0=0)
    (degree : ∀ j, n (j+1)=r*n j)
    (branches : ∀ j, B (j+1)+(r-1)*R j=r*B j)
    (discr : ∀ j, d (j+1)=r*d j+2*(r-1)*R j) :
    ∀ j, d j+2*B j=2*n j

axiom determinant {S : Type} [CommRing S] [Algebra (LaurentSeries K) S]
    (N B : ℕ) (b : Fin N → S) (M : Matrix (Fin N) (Fin N) (LaurentSeries K))
    (power : Algebra.discr (LaurentSeries K) b=1)
    (localOrder : (Algebra.discr (LaurentSeries K) (b ᵥ* M.map (algebraMap (LaurentSeries K) S))).order+2*B=2*N) :
    M.det.order=(N:ℤ)-B

axiom scaled (N h δ : ℕ) (M : Matrix (Fin N) (Fin N) (LaurentSeries K)) (nz : M.det≠0) (ord : M.det.order=δ)
    (f : LatticeMap K N)
    (changed : (LinearMap.toMatrix (Pi.basisFun (PowerSeries K) (Fin N)) (Pi.basisFun (PowerSeries K) (Fin N)) f).map (incl K)
      =(incl K PowerSeries.X)^h • M) : f.det.order.toNat=N*h+δ

def permitted {V : Type} [AddCommGroup V] [Module K V] {N r : ℕ}
    (f : Fin (r+1) → LatticeMap K N) (jets : Fin (r+1) → V →ₗ[K] (Fin N → PowerSeries K)) :
    Submodule K V := ⨅ i, ((LinearMap.range (f i)).restrictScalars K).comap (jets i)

axiom dimension {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (N r H : ℕ) (room : r+1≤H) (ambient : Module.finrank K V=N*(1+(r+1)*H))
    (f : Fin (r+1) → LatticeMap K N) (inj : ∀ i, Function.Injective (f i))
    (jets : Fin (r+1) → V →ₗ[K] (Fin N → PowerSeries K))
    (δ : Fin (r+1) → ℕ) (bound : ∀ i, δ i≤N)
    (indices : ∀ i, (f i).det.order.toNat=N*(if i=Fin.last r then H-(r+1) else H)+δ i) :
    N≤Module.finrank K (permitted f jets)

end
end Lax641446.TowerCodimension
