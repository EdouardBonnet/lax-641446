import Lax641446.TowerPole
import Lax641446.TowerIntegral
import Mathlib.RingTheory.AdjoinRoot

/-!
---
title: The totally ramified place at infinity in every tower step
type: lemma
---
A generator with a simple pole gives an irreducible degree-r polynomial
over its global field. The next field again embeds in a Laurent field
with the inverse generator as uniformizer.
-/
namespace Lax641446.TowerInfinity
open Polynomial Lax641446.TowerIntegral
noncomputable section
variable {K F : Type} [Field K] [Field F]

def rhs (r : ℕ) (x : F) := ((x⁻¹)^r + x⁻¹)⁻¹

def nextPolynomial (r : ℕ) (x : F) : Polynomial F := X^r + X - C (rhs r x)

axiom step (r : ℕ) (large : 1<r) (x : F) (v : F →+* LaurentSeries K)
    (pole : v x=(incl K PowerSeries.X)⁻¹) :
    let p := nextPolynomial r x
    Irreducible p ∧ p.natDegree=r ∧ ∃ next : AdjoinRoot p →+* LaurentSeries K,
      next (AdjoinRoot.root p) = (incl K PowerSeries.X)⁻¹

end
end Lax641446.TowerInfinity
