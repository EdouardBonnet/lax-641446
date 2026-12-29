import Lax641446.RowElimination

/-!
---
title: Ordered selection of systematic rows
type: construction
---
Scan the coordinate positions in order. Use the first position
supporting a nonzero entry as a pivot, project it out, then recurse.
On return subtract the contributions at the remaining pivots.
-/
namespace Lax641446.RowNormalization
open Lax641446.RowElimination

variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}

def first (B : List (Row F m)) :=
  (List.finRange m).find? fun j => B.any (fun x => decide (x j ≠ 0))

def extend {d : ℕ} (v : Row F m) (j : Fin m)
    (P : (Fin d → Row F m) × (Fin d → Fin m)) :
    (Fin (d+1) → Row F m) × (Fin (d+1) → Fin m) :=
  let u := tabulate (v - ∑ i, v (P.2 i) • P.1 i)
  (Fin.cons u P.1, Fin.cons j P.2)

def select (B : List (Row F m)) : (d : ℕ) → Option ((Fin d → Row F m) × (Fin d → Fin m))
  | 0 => some (Fin.elim0, Fin.elim0)
  | d+1 => (first B).bind fun j =>
      (select (eliminate B (· j)) d).map (extend (pivot B (· j)) j)

axiom systematic (B : List (Row F m)) (d : ℕ) (large : d ≤ Module.finrank F (space B)) :
    ∃ R t, select B d = some (R,t) ∧ (∀ i, R i ∈ space B) ∧
      ∀ i j, R i (t j) = if i=j then 1 else 0

end Lax641446.RowNormalization
