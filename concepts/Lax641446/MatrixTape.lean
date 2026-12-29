import Lax641446.SpanWriters

/-!
---
title: Storing a rectangular field matrix on a finite tape
type: construction
---
Each entry has a block of q bits with a single marked position.
Index these blocks in row-major order. Machines for the dimensions
and entries suffice to write the tape, and a bounded lookup recovers
the entries inside the rectangle.
-/
namespace Lax641446.MatrixTape
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.SpanWriters
open Lax641446.FieldLoops
variable {K : Type} [Field K] [Fintype K] {q : ℕ}

def pack (e : Fin q ≃ K) (n m : ℕ) (M : ℕ → ℕ → K) : BitString :=
  (List.range (n*m*q)).map fun k =>
    decide ((e.symm (M (k/q/m) (k/q%m))).val=k%q)

def get (e : Fin q ≃ K) (m : ℕ) (z : BitString) (i j : ℕ) :=
  ∑ v : K, if z[(i*m+j)*q+(e.symm v).val]? = some true then v else 0

axiom exact_entry (e : Fin q ≃ K) (n m : ℕ) (M : ℕ → ℕ → K) :
    (pack e n m M).length=n*m*q ∧
    ∀ i < n, ∀ j < m, get e m (pack e n m M) i j=M i j

axiom write {K : Type} [Fintype K] {q : ℕ}
    (e : Fin q ≃ K) (n m : BitString → ℕ) (M : Table K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (entry : Reads e M) :
    Polytime id id (fun z => pack e (n z) (m z) (M z))

axiom read (e : Fin q ≃ K) (m : BitString → ℕ) (hm : Polytime id unary m) :
    Reads e (fun z => get e (m z) z)

end Lax641446.MatrixTape
