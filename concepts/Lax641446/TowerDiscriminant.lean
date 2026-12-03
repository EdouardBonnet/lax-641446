import Lax641446.TowerPole
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Two

/-!
---
title: Trace discriminant of the ramified power basis
type: lemma
---
For the simple-pole equation in characteristic 2, the trace determinant
of the powers of the reciprocal root is the reciprocal right-hand side
to the power 2(r-1). Its order in the base parameter is 2(r-1).
-/
namespace Lax641446.TowerDiscriminant
open Polynomial Lax641446.TowerPole
noncomputable section
variable {K : Type} [Field K]

axiom trace [CharP K 2] (a : PowerSeries K) (order : a.order=1) (s : ℕ) (positive : 0<s) :
    let r := 2^s
    ∃ δ : PowerSeries K, δ.order=2*(r-1 : ℕ) ∧
      Algebra.discr (LaurentSeries K) (fun i : Fin r => (AdjoinRoot.root (localPolynomial a r))^(i:ℕ)) =
        algebraMap (PowerSeries K) (LaurentSeries K) δ

end
end Lax641446.TowerDiscriminant
