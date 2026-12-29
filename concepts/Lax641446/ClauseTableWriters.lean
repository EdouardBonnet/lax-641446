import Lax641446.ClauseNumbering
import Lax641446.FieldLoops

/-!
---
title: Computing the public interpolation from matrix entries in polynomial time
type: construction
---
The input tape carries both a formula and the seed determining the
query matrix. Given machines for extracting the formula and the
nine blocks of matrix entries, evaluate the public polynomial over
the fixed field using the numbered subset loops.
-/
namespace Lax641446.ClauseTableWriters
open Lax641446.ClauseInterpolation Lax641446.MinorSlack Lax641446.GapReduction
open Lax641446.FormulaAddresses Lax641446.MatrixEncoding Lax641446.FieldLoops

abbrev Entries (K : Type) := BitString → Fin 3 → Fin 3 → ℕ → ℕ → K

def matrix {K : Type} (M : Entries K) (z : BitString) (d : ℕ) : Mat (Triple (Fin d)) K :=
  fun i j => M z i.1 j.1 i.2.val j.2.val

axiom machine {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : K ≃ Fin q) (src : BitString → BitString) (source : Polytime id id src)
    (M : Entries K) (access : ∀ i j, Polytime indexCode (code e)
      (fun p => M p.1.1 i j p.1.2 p.2)) (a : Pattern) :
    ∃ v : BitString → K, Polytime id (code e) v ∧
      ∀ z F, src z = encodeFormula F →
      v z = publicTable F (address F) a (matrix M z (width F))

end Lax641446.ClauseTableWriters
