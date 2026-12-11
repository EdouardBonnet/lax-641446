import Lax641446.TableWriters

/-!
---
title: Summing discrete seeds and fixed numerical tables in polynomial time
type: construction
---
Each discrete seed has an integer weight over a common denominator. It
selects a row of a fixed table of rounded numerical masses and a key for
each slot. Summing the contributions gives integer weights for demand
and comparison on the same graph that the score experiment defines.
-/
namespace Lax641446.SeedTables
open Lax641446.IntegerReplication Lax641446.RationalTables Lax641446.TableWriters Lax641446.ReplicatedMatrix
open Lax641446.GapReduction Lax641446.ScoreTables Lax641446.MatrixEncoding Lax641446.CompiledInstances

structure Menu where
  patterns : ℕ
  slots : ℕ
  cell : Fin patterns → Fin slots → ℕ

def Menu.entry (M : Menu) (p j : ℕ) :=
  ∑ a : Fin M.patterns, ∑ v : Fin M.slots, if p=a.val ∧ j=v.val then M.cell a v else 0

structure Seeds where
  count : ℕ
  denominator : ℕ
  weight : ℕ → ℕ
  pattern : ℕ → ℕ
  key : ℕ → ℕ → ℕ

def Seeds.accumulate (S : Seeds) (M : Menu) (i : ℕ) :=
  ∑ s ∈ Finset.range S.count, S.weight s * ∑ j ∈ Finset.range M.slots,
    if S.key s j=i then M.entry (S.pattern s) j else 0

def Seeds.divisor (S : Seeds) (M : Menu) (p : ℕ) := S.denominator*(p*(M.slots+1))

noncomputable def roundedEntry (up : Bool) (d : ℕ) (x : ℝ) := if up then ⌈(d:ℝ)*x⌉₊ else ⌊(d:ℝ)*x⌋₊

structure Presents {k : ℕ} (S : Seeds) (M : Menu) (X : Experiment k) (p : ℕ) (up : Bool) : Prop where
  count : S.count=X.seeds
  slots : M.slots=X.slots
  positive : 0<S.denominator
  weights : ∀ s : Fin X.seeds, X.seed s=(S.weight s:ℚ)/S.denominator
  keys : ∀ (s : Fin X.seeds) (j : Fin X.slots), S.key s j=(X.key s j).val
  entries : ∀ (s : Fin X.seeds) (j : Fin X.slots),
    M.entry (S.pattern s) j=roundedEntry up (X.denominator p) (X.entry (X.pattern s) j)

structure Programs (S : BitString → Seeds) : Prop where
  count : Polytime id unary (fun z => (S z).count)
  denominator : Polytime id unary (fun z => (S z).denominator)
  weight : Polytime oneIndex unary (fun p => (S p.1).weight p.2)
  pattern : Polytime oneIndex unary (fun p => (S p.1).pattern p.2)
  key : Polytime indexCode unary (fun p => (S p.1.1).key p.1.2 p.2)

def weights (d c : Menu) (S U : Seeds) (keys mult : ℕ) : Table where
  keys := keys
  multiplier := mult
  demand := S.accumulate d
  upper i j := if i=j then 0 else U.accumulate c (j+keys*i)+U.accumulate c (i+keys*j)
  comparisonDen := U.divisor c 1

axiom rounded {k : ℕ} {p : ℕ} {up : Bool} {X : Experiment k} {S : Seeds} {M : Menu}
    (h : Presents S M X p up) (i : Fin k) :
    (if up then X.upper p i else X.lower p i)=(S.accumulate M i:ℚ)/S.divisor M p

axiom writers (T : Formula → Tables) (κ : ℕ) (d c : Menu) (S U : BitString → Seeds) (keys mult : BitString → ℕ)
    (ds : Programs S) (cs : Programs U) (keysRun : Polytime id unary keys) (multRun : Polytime id unary mult)
    (sizes : ∀ F, keys (encodeFormula F)=(T F).keys ∧ mult (encodeFormula F)=(T F).multiplier κ)
    (demand : ∀ F, Presents (S (encodeFormula F)) d (T F).demand (10^6) false)
    (comparison : ∀ F, Presents (U (encodeFormula F)) c (T F).comparison 1 true) : Writers (fun F => (T F).core κ)
end Lax641446.SeedTables
