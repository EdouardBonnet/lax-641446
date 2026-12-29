import Lax641446.TowerCompanion
import Lax641446.TowerPowerTest

/-!
---
title: Computing the rational coefficients of the Frobenius powers of tower monomials
type: construction
---
Multiply the companion matrices for the exponents of the specified
monomial. Repeated small powers give its Frobenius power over the
ground field. The column indexed by the unit monomial gives precisely
the rational coordinates tested at the exceptional points.
-/
namespace Lax641446.TowerCompanionPowers
open Lax641446.TowerCompanion Lax641446.TowerField Lax641446.TowerInfinity

def word {r n : ℕ} (u : Index r n) : Entries r n :=
  (List.ofFn (fun i : Fin n => power ((build r n).generator i) (u i).val)).foldr product (scalar .one)

def iteratePower {r n : ℕ} (q : ℕ) (A : Entries r n) : ℕ → Entries r n
  | 0 => A
  | k+1 => power (iteratePower q A k) q

def coefficient {r n : ℕ} (pos : 0<r) (q k : ℕ) (j u : Index r n) : Term :=
  iteratePower q (word u) k j (fun _ => ⟨0,pos⟩)

axiom coordinates {K : Type} [Field K] (r : ℕ) (large : 1<r) (n : ℕ)
    (L : Level K r n) (q k : ℕ) (j u : Index r n) :
    let b := rhs r (RatFunc.X : RatFunc K)⁻¹
    L.basis.repr ((L.basis u)^(q^k)) j =
      Term.value b b⁻¹ (coefficient (by omega : 0<r) q k j u)

end Lax641446.TowerCompanionPowers
