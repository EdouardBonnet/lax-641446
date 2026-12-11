import Lax641446.CompiledInstances
import Mathlib.Data.Rat.Floor

/-!
---
title: Writing the explicit graph matrix from the rational score tables
type: construction
---
The lower demand table and upper comparison table determine every vertex
and capacity by finite sums, rational arithmetic and a scan of the key
blocks. The same procedure writes the binary matrix with either star
weight and optionally appends its normalized threshold.
-/
namespace Lax641446.ReplicatedMatrix
open Lax641446.GapReduction Lax641446.ScoreTables Lax641446.CompiledInstances

structure Input where
  keys : ℕ
  multiplier : ℕ
  lower : Fin keys → ℚ
  upper : Fin keys → Fin keys → ℚ

namespace Input
def retained (I : Input) (i : Fin I.keys) := I.lower i / ∑ j, I.lower j
def count (I : Input) (i : Fin I.keys) : ℕ :=
  if 0<I.retained i then ⌈(I.multiplier:ℚ)*I.retained i⌉₊ else 1
def order (I : Input) := ∑ i, I.count i
def start (I : Input) (i : Fin I.keys) := ∑ r : Fin i.val, I.count (r.castLE i.isLt.le)
def locate (I : Input) (v : ℕ) := (List.finRange I.keys).find? fun i =>
  decide (I.start i≤v ∧ v<I.start i+I.count i)
def auxiliary (I : Input) (i : Fin I.keys) : ℚ := if I.retained i=0 then (I.count i:ℚ)/I.order else 0

def capacity (I : Input) (κ : ℕ) (a b c : ℚ) (u v : ℕ) : ℚ :=
  match I.locate u, I.locate v with
  | some i, some j =>
    let comp := if u=I.start i ∧ v=I.start j then I.upper i j+
      2*κ*(I.auxiliary i*I.retained j+I.auxiliary j*I.retained i) else 0
    let arc (u v : ℕ) (i : Fin I.keys) : ℚ := if u≠v ∧ I.start i=v then 1 else 0
    a*comp+(b+c/I.order)*(arc u v i+arc v u j)
  | _,_ => 0

def graph (I : Input) (κ : ℕ) (a b c : ℚ) : BitString :=
  encodeNat I.order ++ (List.finRange I.order).flatMap fun (u : Fin I.order) =>
    (List.finRange I.order).flatMap fun (v : Fin I.order) => encodeRat (I.capacity κ a b c u v)

def instanceBits (I : Input) (κ : ℕ) (a b c t : ℚ) :=
  block (I.graph κ a b c) ++ encodeRat (t/(I.order:ℚ)^2)
end Input

noncomputable def input (T : Tables) (κ : ℕ) : Input :=
  ⟨T.keys,T.multiplier κ,T.demand.lower (10^6),T.upper⟩

axiom locate (T : Tables) (κ : ℕ) (v : Fin (T.blocks κ).order) :
    (input T κ).locate v=some ((T.blocks κ).key v) ∧
    (input T κ).start ((T.blocks κ).key v)=((T.blocks κ).center ((T.blocks κ).key v)).val

axiom encode (T : Tables) (κ : ℕ) (a b c : ℚ≥0) (t : ℚ) (ht : 0<t) :
    (input T κ).graph κ a b c=encodeGraph (graphAt (T.core κ) a b c) ∧
      (input T κ).instanceBits κ a b c t=encodeInstance (instanceAt (T.core κ) a b c t ht)
end Lax641446.ReplicatedMatrix
