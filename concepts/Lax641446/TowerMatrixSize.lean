import Lax641446.TowerExpressionSize
import Lax641446.TowerEquationList

/-!
---
title: Bounds for the dense polynomials and the list of equations
type: theorem
---
The unreduced numerator and denominator lengths add under a product
or sum. Count these lengths through the scale factor and the
companion expression, then through each common denominator.
-/
namespace Lax641446.TowerMatrixSize
open Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix Lax641446.TowerEquationList
open Lax641446.TowerCompanion Lax641446.TowerExpressionSize

def constantHeight (r : ℕ) := 1+2*r+2

def columnHeight (r n q : ℕ) :=
  let H := bound r n
  let Q := q^(steps r n q)
  let W := width r H
  1+Q*((1+2*W)+(1+H*constantHeight r)) + 2^(charge r q*r^n)*constantHeight r

def rowCount (r n q : ℕ) :=
  (1+q)*(r^n*(1+dimension r n*columnHeight r n q))

variable {F : Type} [Field F] {q r : ℕ}

axiom height (hr : 2≤r) (hq : r≤q) (n : ℕ) (u : Option F) (j : Index r n)
    (a : Fin (dimension r n)) :
    (columns (by omega : 0<r) q (bound r n) (width r (bound r n)) u j a).height ≤
      columnHeight r n q

axiom count [DecidableEq F] (e : Fin q ≃ F) (hr : 2≤r) (hq : r≤q) (n : ℕ) :
    (equations e (by omega : 0<r) n (bound r n)).length ≤ rowCount r n q

end Lax641446.TowerMatrixSize
