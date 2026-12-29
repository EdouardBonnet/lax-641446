import Lax641446.EliminationWriters
import Lax641446.RowNormalization

/-!
---
title: Polynomial-time selection of systematic rows
type: construction
---
Keep a rectangular array with space for the original generators and
one extra row per pivot. Each new pivot projects out its coordinate
from every earlier row, including the pivots already saved.
-/
namespace Lax641446.NormalizationWriters
open Lax641446.SpanWriters Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.EliminationWriters Lax641446.RowNormalization

axiom normalize {K : Type} [Field K] [DecidableEq K] [Fintype K] {q : ℕ}
    (e : Fin q ≃ K) (n m d : BitString → ℕ) (A : Table K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (hd : Polytime id unary d)
    (ha : Reads e A) :
    ∃ B : Table K, Reads e B ∧ ∀ z R t, select (rows (n z) (m z) (A z)) (d z) = some (R,t) →
      ∀ (i : Fin (d z)) (j : Fin (m z)), B z i.val j.val = R i j

end Lax641446.NormalizationWriters
