import Lax641446.ImageNumbering
import Lax641446.FieldLoops
import Lax641446.RankWalk

/-!
---
title: Numbering the matrix span from the entries of the pencil
type: construction
---
Read coefficient vectors as base-q numerals. Sum the corresponding
multiples of the outer products and keep one copy of each resulting
matrix. When the coefficient vectors can be enumerated in polynomial
time, this gives a polynomial-time label for any target in the span.
-/
namespace Lax641446.SpanWriters
open Lax641446.RankWalk Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FieldLoops
open Lax641446.ImageNumbering
noncomputable section

abbrev Table (K : Type) := BitString → ℕ → ℕ → K
variable {K : Type} [Field K] {q : ℕ}

def digit (e : Fin q ≃ K) (n i : ℕ) : K :=
  if h : 0<q then e ⟨n / q^i % q, Nat.mod_lt _ h⟩ else 0

def cell (e : Fin q ≃ K) (m : ℕ) (p : ℕ → ℕ → K) (n i j : ℕ) :=
  ∑ t ∈ Finset.range m, digit e n t * (p t i * p t j)

def same (e : Fin q ≃ K) (d m : ℕ) (p : ℕ → ℕ → K) (x y : ℕ) :=
  ∀ i < d, ∀ j < d, cell e m p x i j = cell e m p y i j

def hit (e : Fin q ≃ K) (d m : ℕ) (p M : ℕ → ℕ → K) (x : ℕ) :=
  ∀ i < d, ∀ j < d, cell e m p x i j = M i j

def size (e : Fin q ≃ K) (d m : ℕ) (p : ℕ → ℕ → K) := (reps (q^m) (same e d m p)).card

def label (e : Fin q ≃ K) (d m : ℕ) (p M : ℕ → ℕ → K) :=
  rank (q^m) (same e d m p) (hit e d m p M)

axiom numbering (e : Fin q ≃ K) (d m : ℕ) (p : ℕ → ℕ → K) :
    let u := fun t : Fin m => fun i : Fin d => p t i
    ∃ num : span u ≃ Fin (size e d m p), ∀ (A : span u) (M : ℕ → ℕ → K),
      (∀ i j : Fin d, A.val i j=M i j) → (num A).val = label e d m p M

def Reads (e : Fin q ≃ K) (p : Table K) :=
  Polytime indexCode (code e.symm) (fun a => p a.1.1 a.1.2 a.2)

axiom machines {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (d m : BitString → ℕ) (p M : Table K)
    (hd : Polytime id unary d) (hm : Polytime id unary m) (room : Polytime id unary (fun z => q^(m z)))
    (hp : Reads e p) (ht : Reads e M) :
    Polytime id unary (fun z => size e (d z) (m z) (p z)) ∧
    Polytime id unary (fun z => label e (d z) (m z) (p z) (M z))

end
end Lax641446.SpanWriters
