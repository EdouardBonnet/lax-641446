import Lax641446.ComparisonTransfer
import Lax641446.PublicMenu

/-!
---
title: From a conditional score law to the polynomial-time reduction
type: theorem
---
Average over an independent array of public draws. Given a finite
numerical experiment indexed by the predicates and name relations in
the array, it suffices to identify this average with the verified
comparison integral. The resulting graph writers require no algorithm
for integrating over the continuous variables on individual formulas.
-/
namespace Lax641446.HistoryKernel
open MeasureTheory Lax641446.GapReduction Lax641446.RoundedScores Lax641446.ScoreKeys
open Lax641446.UniformComparison Lax641446.ProgramBank Lax641446.ProgramPatterns
open Lax641446.ScoreWriters Lax641446.FundedHistory Lax641446.FormulaSchedule
open Lax641446.ComparisonTemplates Lax641446.CompiledInstances
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {b : Formula → ℕ} {k a : ℕ}

def average (M : Menu I b k) (J : Type) [Fintype J]
    (fit : Fintype.card (Slots J I × Fin k)≤a)
    (N : Numerical (Pattern (Slots J I) k) a)
    (F : Formula) (g : Score (b F) → Score (b F) → ℝ) :=
  ∑ z : Seed M J F, (1/(Fintype.card (Seed M J F):ℝ)) *
    let v := programs M J F z
    let p := pattern v
    let score := fun side x w => N.entry p side x (restrictBits (names v fit) w)
    ∫ x, g (score false x) (score true x) ∂N.law p

axiom integral (M : Menu I b k) (J : Type) [Fintype J]
    (fit : Fintype.card (Slots J I × Fin k)≤a)
    (N : Numerical (Pattern (Slots J I) k) a)
    (C : Lax641446.FiniteIndex.Code (Seed M J))
    (F : Formula) (g : Score (b F) → Score (b F) → ℝ) :
    (scheme (experiment M J fit C) N F).raw g = average M J fit N F g

variable {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}

def Represents (V : Verified H E) (M : Menu I (fun F => (E F).bits) A.common.queries) :=
  ∃ (J : Type) (_inst : Fintype J) (a : ℕ) (_ : V.a≤a)
    (fit : Fintype.card (Slots J I × Fin A.common.queries)≤a)
    (N : Numerical (Pattern (Slots J I) A.common.queries) a),
    ∀ F (g : Score (E F).bits → Score (E F).bits → ℝ), Measurable (Function.uncurry g) →
      (∃ B : ℝ, ∀ x y, |g x y|≤B) → (V.scheme F).raw g=average M J fit N F g

axiom assemble (V : Verified H E) (M : Menu I (fun F => (E F).bits) A.common.queries)
    (i : I) (primary : ∀ F, Lax641446.DemandWriters.Reads (M.reader i false)
      (encodeFormula F) (E F).publicSeeds.primary) (rep : Represents V M) :
    ∃ X : Formula → Source, Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (V.W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q)

end
end Lax641446.HistoryKernel
