import Lax641446.ReplicatedMatrix

/-!
---
title: Integer arithmetic for the replicated graph
type: construction
---
Common integer numerators describe the retained mass and the comparison
table. Summing the retained numerators gives the normalization. Integer
ceilings, prefix sums and interval search recover every block, including
a single auxiliary vertex for each key of zero retained mass.
-/
namespace Lax641446.IntegerReplication
open Lax641446.ReplicatedMatrix Lax641446.ScoreTables

structure Table where
  keys : ℕ
  multiplier : ℕ
  demand : ℕ → ℕ
  upper : ℕ → ℕ → ℕ
  comparisonDen : ℕ

structure Scales where
  comparison : ℕ
  base : ℕ
  light : ℕ
  denominator : ℕ

namespace Table
def mass (R : Table) := ∑ i ∈ Finset.range R.keys, R.demand i
def count (R : Table) (i : ℕ) :=
  if R.demand i=0 then 1 else (R.multiplier*R.demand i+R.mass-1)/R.mass
def start (R : Table) (i : ℕ) := ∑ j ∈ Finset.range i, R.count j
def order (R : Table) := R.start R.keys
def key (R : Table) (v : ℕ) := (List.range R.keys).findIdx (fun i => decide (R.start i≤v ∧ v<R.start i+R.count i))
def slack (R : Table) (i : ℕ) := if R.demand i=0 then R.count i else 0
def arc (R : Table) (u v : ℕ) : ℕ := if u≠v ∧ R.start (R.key u)=v then 1 else 0
def denominator (R : Table) (s : Scales) := s.denominator*R.comparisonDen*R.order*R.mass

def numerator (R : Table) (s : Scales) (κ u v : ℕ) :=
  let i := R.key u
  let j := R.key v
  let rep := if u=R.start i ∧ v=R.start j then 1 else 0
  let tether := 2*κ*R.comparisonDen*(R.slack i*R.demand j+R.slack j*R.demand i)
  s.comparison*rep*(R.upper i j*R.order*R.mass+tether)+
    (s.base*R.order+s.light)*R.comparisonDen*R.mass*(R.arc u v+R.arc v u)
end Table

structure Describes (R : Table) (I : Input) : Prop where
  keys : R.keys=I.keys
  multiplier : R.multiplier=I.multiplier
  mass_pos : 0<R.mass
  comparison_pos : 0<R.comparisonDen
  retained : ∀ i : Fin I.keys, I.retained i=(R.demand i:ℚ)/R.mass
  upper : ∀ i j : Fin I.keys, I.upper i j=(R.upper i j:ℚ)/R.comparisonDen

axiom population {T : Tables} {κ : ℕ} (R : Table) (h : Describes R (input T κ)) :
    R.order=(T.blocks κ).order ∧ ∀ v : Fin (T.blocks κ).order,
      R.key v=((T.blocks κ).key v).val ∧ R.start (R.key v)=((T.blocks κ).center ((T.blocks κ).key v)).val

axiom capacity {T : Tables} {κ : ℕ} (R : Table) (h : Describes R (input T κ))
    (s : Scales) (hs : 0<s.denominator) (u v : Fin (T.blocks κ).order) :
    (R.numerator s κ u v:ℚ)/R.denominator s =
      (input T κ).capacity κ ((s.comparison:ℚ)/s.denominator) ((s.base:ℚ)/s.denominator) ((s.light:ℚ)/s.denominator) u v
end Lax641446.IntegerReplication
