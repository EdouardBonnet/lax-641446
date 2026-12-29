import Lax641446.TowerZeroCount

/-!
---
title: Explicit ordering of all rational tuple evaluations
type: construction
---
Start with the field elements of nonzero trace. For each current
tuple enumerate the solutions of the next additive equation in a
fixed field order and prepend each solution. This orders the rational
positions independently of any choice of Laurent charts.
-/
namespace Lax641446.TowerTupleList
open Lax641446.TowerZeroCount Lax641446.TowerField
variable {F K : Type} [Field F] [DecidableEq F] [Field K] [Algebra F K] {q : ℕ}

def addPoly (s : ℕ) (x : F) := x^(2^s)+x
def extend (field : List F) (s : ℕ) (xs : List F) :=
  let x := xs.headD 0
  (field.filter fun y => decide (addPoly s y=x^(2^s+1)/addPoly s x)).map (·::xs)

def enumerate (e : Fin q ≃ F) (s : ℕ) : ℕ → List (List F)
  | 0 => ((List.ofFn e).filter fun x => decide (addPoly s x ≠ 0)).map (fun a => [a])
  | n+1 => (enumerate e s n).flatMap (extend (List.ofFn e) s)

def tuple (e : Fin q ≃ F) (s n : ℕ) (j : Fin (enumerate e s n).length) : Fin (n+1) → F :=
  fun i => ((enumerate e s n).get j)[i.val]?.getD 0

variable [Fintype F] [CharP F 2]

axiom listing (e : Fin q ≃ F) (s n : ℕ) :
    (enumerate e s n).Nodup ∧ (enumerate e s n).toFinset = Lax641446.TowerPoints.tuples F s n

axiom positions (e : Fin q ≃ F) (s n : ℕ) (L : Level K (2^s) n) (D : Atlas F s n L) :
    ∃ num : Positions F s n ≃ Fin (enumerate e s n).length, ∀ i, tuple e s n (num i)=D.tuple i

end Lax641446.TowerTupleList
