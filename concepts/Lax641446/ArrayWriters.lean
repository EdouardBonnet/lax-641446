import Lax641446.MatrixIteration

/-!
---
title: Bounded array iteration on encoded inputs
type: construction
---
A reader need only agree with the intended data on valid indices
and valid inputs. At intermediate times the input consists of the
original data, the counter and the packed array. This allows
the dimensions and the meaning of the entries to change with the
stage inside one fixed rectangular bound.
-/
namespace Lax641446.ArrayWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.MatrixIteration
open Lax641446.MatrixTape Lax641446.SpanWriters

variable {α K : Type} [Fintype K] {q : ℕ}

def Cells (e : Fin q ≃ K) (c : α → BitString) (n m : α → ℕ) (A : α → Grid K) :=
  ∃ B : Table K, Reads e B ∧ ∀ x, agree (n x) (m x) (B (c x)) (A x)

def snapshot (e : Fin q ≃ K) (c : α → BitString) (n m k : α → ℕ)
    (A : α → ℕ → Grid K) (p : (x : α) × Fin (k x)) :=
  encodePair (c p.1,encodePair (unary p.2,pack e (n p.1) (m p.1) (A p.1 p.2)))

axiom iterate {α K : Type} [Field K] [Fintype K] {q : ℕ}
    (e : Fin q ≃ K) (c : α → BitString) (n m k : α → ℕ) (A : α → ℕ → Grid K)
    (hn : Polytime c unary n) (hm : Polytime c unary m) (hk : Polytime c unary k)
    (init : Cells e c n m (fun x => A x 0))
    (step : Cells e (snapshot e c n m k A) (fun p => n p.1) (fun p => m p.1)
      (fun p => A p.1 (p.2.val+1))) :
    Cells e c n m (fun x => A x (k x))

end Lax641446.ArrayWriters
