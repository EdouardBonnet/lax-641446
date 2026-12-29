import Lax641446.ClauseSubsetSums
import Lax641446.FormulaClauseWriters

/-!
---
title: Numbered subset loops evaluating the public clause polynomial
type: construction
---
A subset of the three address blocks is a triple of binary numbers.
Use this same enumeration for the coefficient sum and for the
determinant sum. Each loop ranges over at most the cube of the
number of individual addresses.
-/
namespace Lax641446.ClauseNumbering
open Lax641446.ClauseInterpolation Lax641446.MinorSlack Lax641446.GapReduction
open Lax641446.FormulaAddresses

abbrev Index (d : ℕ) := Fin 3 → Fin (2^d)

variable {d : ℕ} {K : Type} [Field K]

def subset (x : Index d) : Finset (Triple (Fin d)) :=
  Finset.univ.filter fun i => (x i.1).val.testBit i.2.val

def subsum (x : Index d) (f : Index d → K) :=
  ∑ y : Index d, if subset y ⊆ subset x then f y else 0

def minor (A : Mat (Triple (Fin d)) K) (x : Index d) :=
  subsum x fun y => ∏ j ∈ subset x, ∑ i ∈ subset y, A i j

def evaluate (F : Formula) (f : BitString → Bool) (A : Mat (Triple (Fin (width F))) K) :=
  ∑ x : Index (width F), (subsum x fun y =>
    if f (FormulaClauseWriters.input F fun i => (y i).val) then 1 else 0) * minor A x

axiom indices (F : Formula) :
    Function.Bijective (subset (d:=width F)) ∧
      Fintype.card (Index (width F)) ≤ (2*(3*formulaSize F+1))^3

axiom compute (a : Pattern) :
    ∃ f : BitString → Bool, Polytime id encodeBool f ∧
      ∀ (F : Formula) (K : Type) [Field K] [CharP K 2] (A : Mat (Triple (Fin (width F))) K),
        evaluate F f A=publicTable F (address F) a A

end Lax641446.ClauseNumbering
