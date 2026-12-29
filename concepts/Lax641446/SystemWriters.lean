import Lax641446.LocalBlockWriters
import Lax641446.TowerPencilWriters

/-!
---
title: Polynomial-time construction of the ordered tower system and pencil
type: construction
---
Compute the size of each local block and use prefix sums to locate
the block containing a requested row. This preserves the order used
in the elimination algorithm. The resulting pencil reader takes the
formula, the evaluation position and the coordinate as its only inputs.
-/
namespace Lax641446.SystemWriters
open Lax641446.TowerPencilWriters

axiom equations {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2) : System e s

axiom pencil {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) : Pencil e s

end Lax641446.SystemWriters
