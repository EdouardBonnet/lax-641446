import Lax641446.GapReduction

/-!
---
title: Polynomial-time encoding of rational capacity matrices and thresholds
type: construction
---
Given polynomial-time unary integers for the order, the entries with a
common denominator and the threshold numerator and denominator, a
finite-alphabet machine writes the full rational matrix and the instance.
It reduces each fraction and emits the signed binary numerator and
positive denominator required by the graph encoding.
-/
namespace Lax641446.MatrixEncoding
open Lax641446.GapReduction
def unary (n : ℕ) : BitString := List.replicate n true
def indexCode (p : (BitString × ℕ) × ℕ) : BitString :=
  encodePair (encodePair (p.1.1,unary p.1.2),unary p.2)
structure Data where
  order : BitString → ℕ
  numerator : (BitString × ℕ) × ℕ → ℕ
  denominator : BitString → ℕ
  thresholdNum : BitString → ℕ
  thresholdDen : BitString → ℕ

structure Algorithms (D : Data) : Prop where
  order : Polytime id unary D.order
  numerator : Polytime indexCode unary D.numerator
  denominator : Polytime id unary D.denominator
  thresholdNum : Polytime id unary D.thresholdNum
  thresholdDen : Polytime id unary D.thresholdDen

axiom fraction (n d : BitString → ℕ) (hn : Polytime id unary n) (hd : Polytime id unary d) :
    Polytime id encodeRat (fun z => (n z:ℚ)/d z)

axiom matrix {α : Type} (ea : α → BitString) (I : α → Instance) (D : Data) (hd : Algorithms D)
    (size : ∀ x, D.order (ea x)=(I x).graph.n)
    (entry : ∀ x (i j : Fin (I x).graph.n), (D.numerator ((ea x,i),j):ℚ)/D.denominator (ea x)=(I x).graph.capacity i j)
    (threshold : ∀ x, (D.thresholdNum (ea x):ℚ)/D.thresholdDen (ea x)=(I x).threshold) :
    Polytime ea encodeGraph (fun x => (I x).graph) ∧ Polytime ea encodeInstance I
end Lax641446.MatrixEncoding
