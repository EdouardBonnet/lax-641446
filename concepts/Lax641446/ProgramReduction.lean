import Lax641446.LineWriters
import Lax641446.ScoreWriters

/-!
---
title: Reducing the experiment construction to ordinary tests and numerical comparisons
type: theorem
---
The ordinary list starts with the binary line test. Fixing the field
layout and the test arities permits one set of algorithms to serve
all formulas. The second input supplies the weighted numerical
comparisons for these same primary and replacement programs.
-/
namespace Lax641446.ProgramReduction
open Lax641446.LineWriters Lax641446.ScoreWriters Lax641446.FreshWriters
open Lax641446.GapReduction Lax641446.TargetWriters Lax641446.DemandWriters
open Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.CompiledInstances
open Lax641446.PrimitiveFamily Lax641446.RoundedScores
noncomputable section
open scoped Classical
variable {q : ℕ} {A : Calibration q} {mix : ℝ}

structure Ordinary (E : Tests A mix) where
  L : Layout
  n : ℕ
  ar : Fin (n+1) → ℕ
  first : ar 0=L.slots
  T : ∀ i, Draws (ar i)
  k : ℕ
  room : 8≤k
  pos : ∀ i, 0<ar i
  fit : ∀ i, ar i≤k
  length : A.common.queries=A.common.length*k
  field : ∀ F, layout (E F).D.questions=L
  tests : ∀ F, ∃ e : (E F).D.count=n+1, ∀ i,
    Sampled (T (i.cast e)) (encodeFormula F) ((E F).D.test i)

variable {E : Tests A mix}

abbrev Modes (O : Ordinary E) :=
  Key (Fintype.card (Node (O.n+1) O.ar)) (Fintype.card (Arrow (O.n+1) O.ar)) (A.common.length-1)

axiom samplers (O : Ordinary E) :
    ∃ (P : Draws A.common.queries) (R : Modes O → Draws A.common.queries × Draws A.common.queries)
      (E' : Tests A mix), ∀ F, Public P R (E' F) ∧ (E' F).bits=(E F).bits

def Comparisons (hq : 0<q) (O : Ordinary E) :=
  ∀ (P : Draws A.common.queries) (R : Modes O → Draws A.common.queries × Draws A.common.queries)
    (E' : Tests A mix), (∀ F, Public P R (E' F) ∧ (E' F).bits=(E F).bits) →
    ∃ (H : Plan (A.funding hq) A.common.queries) (V : Verified H E')
      (S : Lax641446.ComparisonWriters.Samples V.a V.R V.m),
      ∀ F, Lax641446.ComparisonWriters.Reads S (encodeFormula F) (V.scheme F)

axiom reduction (hq : 0<q) (O : Ordinary E) (comp : Comparisons hq O) :
    ∃ (W : ℚ) (X : Formula → Source), Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q)

end
end Lax641446.ProgramReduction
