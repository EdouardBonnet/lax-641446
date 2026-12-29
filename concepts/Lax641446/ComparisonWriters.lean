import Lax641446.DemandWriters
import Lax641446.ComparisonTemplates

/-!
---
title: Writing ordered pairs of rounded comparison keys
type: construction
---
A comparison seed supplies its rational weight, one of finitely many
numerical patterns, and two lists of bit names. Each possible joint
outcome supplies the two local truth tables. The two key numbers give
the index in the ordered table.
-/
namespace Lax641446.ComparisonWriters
open Lax641446.ScoreKeys Lax641446.KeyWriters Lax641446.GapReduction Lax641446.DemandWriters
open Lax641446.MatrixEncoding Lax641446.TableWriters Lax641446.SeedTables Lax641446.ComparisonTemplates
noncomputable section
open scoped Classical

abbrev Outcome (a R m : ℕ) := Fin (Fintype.card (Tables a (2*R*m+1)))

structure Samples (a R m : ℕ) where
  count : BitString → ℕ
  denominator : BitString → ℕ
  weight : BitString → ℕ → ℕ
  pattern : BitString → ℕ → ℕ
  query : BitString → ℕ → Bool → Fin a → ℕ
  patterns : ℕ
  mass : Fin patterns → Outcome a R m → ℝ
  count_time : Polytime id unary count
  den_time : Polytime id unary denominator
  weight_time : Polytime oneIndex unary (fun p => weight p.1 p.2)
  pattern_time : Polytime oneIndex unary (fun p => pattern p.1 p.2)
  query_time : ∀ side i, Polytime oneIndex unary (fun p => query p.1 p.2 side i)

variable {b a R m : ℕ}

def massAt (R m : ℕ) (U : Scheme b a) (p : Fin U.patterns) (j : Outcome a R m) :=
  (U.law p).real {v | Fintype.equivFin _ (fun side row =>
    gridIndex R m (U.entry p side v row) : Tables a (2*R*m+1)) = j}

structure Reads (S : Samples a R m) (x : BitString) (U : Scheme b a) : Prop where
  count : S.count x = U.seeds
  positive : 0<S.denominator x
  weights : ∀ s : Fin U.seeds, U.weight s = (S.weight x s:ℚ)/S.denominator x
  query : ∀ (s : Fin U.seeds) side i, S.query x s side i = name (U.names s side i)
  entries : ∀ s : Fin U.seeds, ∃ p : Fin S.patterns, S.pattern x s = p.val ∧
    ∀ j, S.mass p j = massAt R m U (U.pattern s) j

axiom compile (S : Samples a R m) (B : Reader a (2*R*m+1)) (hm : 0<m)
    (bits : BitString → ℕ) (ht : Polytime id unary bits) :
    ∃ (M : Menu) (P : BitString → Seeds), Programs P ∧
      ∀ {b : ℕ} (U : Scheme b a) (x : BitString), bits x = b → Reads S x U →
        Presents (P x) M (template (coding B hm b) U).experiment 1 true

end
end Lax641446.ComparisonWriters
