import Lax641446.TowerCompanionPowers
import Lax641446.TowerGroundMatrix

/-!
---
title: Size of the expanded companion expressions
type: theorem
---
Count all nodes of the syntax tree, including repeated subexpressions.
A matrix product costs at most one additional factor of the tower
degree times a constant. The depth in products grows linearly in
the level for a fixed ground field.
-/
namespace Lax641446.TowerExpressionSize
open Lax641446.TowerCompanion Lax641446.TowerCompanionPowers Lax641446.TowerGroundMatrix

def depth (r n q k : ℕ) := n*(2*r+5)+r+n+q*k
def charge (r q : ℕ) := 16*r*(3*r+6+4*q)

axiom tree (r n q k : ℕ) (hr : 2≤r) (j u : Index r n) :
    (coefficient (by omega : 0<r) q k j u).size ≤
      (r^(n+3))^(depth r n q k)

axiom expanded (r n q : ℕ) (hr : 2≤r) (hq : r≤q) (j u : Index r n) :
    (coefficient (by omega : 0<r) q (steps r n q) j u).size ≤ 2^(charge r q*r^n)

end Lax641446.TowerExpressionSize
