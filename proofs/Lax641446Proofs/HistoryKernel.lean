import Lax641446.HistoryKernel
import Lax641446Proofs.ComparisonTransfer
import Lax641446Proofs.PublicMenu

namespace Lax641446Proofs.HistoryKernel
open MeasureTheory Lax641446.GapReduction Lax641446.RoundedScores Lax641446.ScoreKeys
open Lax641446.UniformComparison Lax641446.ProgramBank Lax641446.ProgramPatterns
open Lax641446.ScoreWriters Lax641446.FundedHistory Lax641446.FormulaSchedule
open Lax641446.ComparisonTemplates Lax641446.CompiledInstances Lax641446.HistoryKernel
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [Fintype I] {b : Formula → ℕ} {k a : ℕ}

/--
---
conclusion: Lax641446.HistoryKernel.integral
---
Reindex the raw comparison sum by the entire product of public
seed spaces. All weights are the reciprocal of its cardinality.
The numerical experiment uses only the finite pattern, and the
same list of actual names evaluates both local scores.
-/
theorem integral (M : Menu I b k) (J : Type) [Fintype J]
    (fit : Fintype.card (Slots J I × Fin k)≤a)
    (N : Numerical (Pattern (Slots J I) k) a)
    (C : Lax641446.FiniteIndex.Code (Seed M J))
    (F : Formula) (g : Score (b F) → Score (b F) → ℝ) :
    (scheme (experiment M J fit C) N F).raw g = average M J fit N F g := by
  have card : Fintype.card (Seed M J F)=C.count F :=
    (Fintype.card_congr (C.num F)).trans (Fintype.card_fin _)
  unfold Scheme.raw Lax641446.HistoryKernel.average
  rw [←(C.num F).symm.sum_comp]
  have sc {d : ℕ} (U : Scheme d a) side s x : U.score side s x =
      fun w => U.entry (U.pattern s) side x (restrictBits (U.names s side) w) := rfl
  simp only [sc,scheme,experiment,Equiv.symm_apply_apply,card,
    Rat.cast_div,Rat.cast_one,Rat.cast_natCast]

variable {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}

/--
---
conclusion: Lax641446.HistoryKernel.assemble
---
The independent draws admit a common product numbering and
a polynomial-time reader for its patterns. Convert the integral
identity to equality of the two comparison laws on bounded
measurable tests. All new seeds have positive weight, so the
comparison transfer theorem supplies the graph and threshold.
-/
theorem assemble (V : Verified H E) (M : Menu I (fun F => (E F).bits) A.common.queries)
    (i : I) (primary : ∀ F, Lax641446.DemandWriters.Reads (M.reader i false)
      (encodeFormula F) (E F).publicSeeds.primary) (rep : Represents V M) :
    ∃ X : Formula → Source, Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (V.W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q) := by
  obtain ⟨J,inst,a,large,fit,N,rep⟩ := rep
  obtain ⟨C,read⟩ := Lax641446.ProgramBank.build M J fit
  let D := experiment M J fit C
  obtain ⟨S,hS⟩ := Lax641446.UniformComparison.sampler D read N V.R V.m
  have same (F : Formula) : Lax641446.ComparisonTransfer.Same (V.scheme F) (scheme D N F) := by
    intro g mg bg
    exact (rep F g mg bg).trans (Lax641446.HistoryKernel.integral M J fit N C F g).symm
  apply Lax641446.ComparisonTransfer.assemble V a large _ same _ (M.reader i false) S primary hS
  intro F s
  change (0:ℚ)<1/(D.index.count F:ℚ)
  have := D.pos F
  positivity

end
end Lax641446Proofs.HistoryKernel
