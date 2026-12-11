import Lax641446.IntegerReplication
import Lax641446.MatrixEncoding
import Lax641446.WriterBounds

/-!
---
title: Polynomial-time graph construction from the integer score tables
type: construction
---
For a fixed gap, give uniform machines for the number of keys, the
replication multiplier, the common comparison denominator and the
indexed integer weights. These machines suffice to write the replicated
graph at every fixed rational scale and to append its threshold.
-/
namespace Lax641446.TableWriters
open Lax641446.GapReduction Lax641446.IntegerReplication Lax641446.ScoreTables Lax641446.MatrixEncoding
open Lax641446.CompiledInstances Lax641446.ReplicatedMatrix

def oneIndex (p : BitString × ℕ) := encodePair (p.1,unary p.2)

structure Readers (R : BitString → Table) : Prop where
  keys : Polytime id unary (fun z => (R z).keys)
  multiplier : Polytime id unary (fun z => (R z).multiplier)
  comparisonDen : Polytime id unary (fun z => (R z).comparisonDen)
  demand : Polytime oneIndex unary (fun p => (R p.1).demand p.2)
  upper : Polytime indexCode unary (fun p => (R p.1.1).upper p.1.2 p.2)

axiom writers (T : Formula → Tables) (κ : ℕ) (R : BitString → Table) (read : Readers R)
    (correct : ∀ F, Describes (R (encodeFormula F)) (input (T F) κ)) : Writers (fun F => (T F).core κ)
end Lax641446.TableWriters
