import Lax641446.SplitPrices
import Lax641446Proofs.HistoryPrices
import Lax641446Proofs.ScoreIntegrals
import Lax641446Proofs.CommonMenu

namespace Lax641446Proofs.SplitPrices
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.RoundedScores
open Lax641446.CumulativeComparison Lax641446.HistoryProjection Lax641446.HistoryVariation
open Lax641446.ScoreIntegrals Lax641446.AdjacentNoise Lax641446.CellSmoothing
open Lax641446.ForcedHistory Lax641446.StageComparisons Lax641446.FiniteLaws
open Lax641446.FormulaComparisons Lax641446.ComparisonTemplates
open scoped Classical
noncomputable section
open Lax641446.HistoryPrices Lax641446.ConditionalWorld Lax641446.ConditionalHistory
open Lax641446.ProgramBank Lax641446.GapReduction Lax641446.UniformMixtures
open Lax641446.ScorePathMenu
open Lax641446.SplitPrices
set_option backward.isDefEq.respectTransparency false

variable {b k : ℕ} {U : Parameters} {M : Tests b} (H : Plan U k)

/--
---
conclusion: Lax641446.SplitPrices.variation
---
For each cell restrict the mixture to activity at that cell and
adjoin the independent half-derivative and smoothing coordinates.
Apply the averaging identity for the two measurable endpoints.
-/
theorem variation (P : Sampler M k) (j : ℕ)
    (marks : Fin (cells H j-1+1) → Set (Space H M)) (mm : ∀ i, MeasurableSet (marks i))
    {I : Type} [Fintype I] (μ : I → Measure (Space H M)) [∀ i, IsFiniteMeasure (μ i)] :
    Splits (variationCost H j marks (mix μ)) (fun i => variationCost H j marks (μ i)) := by
  unfold variationCost
  refine Lax641446.ScoreIntegrals.sum _ _ (fun i => ?_)
  rw [ScoreIntegrals.onSet _ _ (mm i),ConditionalSlot.fixed]
  exact Lax641446.ScoreIntegrals.condition _ _ (Lax641446.HistoryPrices.cell_measurable H P j i)

/--
---
conclusion: Lax641446.SplitPrices.projected
---
Adjoin the parent derivative and both smoothing vectors to every
conditional measure. The projected endpoints use exactly these
same numerical coordinates at each seed.
-/
theorem projected (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count)))
    {I : Type} [Fintype I] (μ : I → Measure (Space H M)) [∀ i, IsFiniteMeasure (μ i)] :
    Splits (projection H pre s post eq erased (mix μ)) (fun i => projection H pre s post eq erased (μ i)) := by
  unfold projection
  rw [ConditionalSlot.fixed]
  exact Lax641446.ScoreIntegrals.sum _ _ (fun i => Lax641446.ScoreIntegrals.condition _ _
    (Lax641446.HistoryPrices.projection_measurable H P pre s post eq erased i))

theorem prior (P : Sampler M k) (j : ℕ)
    {I : Type} [Fintype I] (μ : I → Measure (Space H M)) [∀ i, IsFiniteMeasure (μ i)] :
    Splits (cumulative H j (mix μ)) (fun i => cumulative H j (μ i)) := by
  let f : Bool → Space H M → Score b := fun s => if s then second H.history j else first H.history
  have m : ∀ s, Measurable (f s) := by
    intro s
    cases s
    · exact CumulativeComparison.measurable_pair H P j false
    · exact CumulativeComparison.measurable_pair H P j true
  exact Lax641446.ScoreIntegrals.scale (Lax641446.ScoreIntegrals.condition μ f m) (weight U)
    (div_nonneg (mul_nonneg U.T_pos.le (Nat.cast_nonneg _)) U.e_pos.le)

theorem smoothed (P : Sampler M k) (j : ℕ)
    {I : Type} [Fintype I] (μ : I → Measure (History M k H.history)) [∀ i, IsFiniteMeasure (μ i)] :
    Splits (adjacent H j (mix μ)) (fun i => adjacent H j (μ i)) := by
  have pos := fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1
  have := (Lax641446.HistoryNoise.support (M:=M) k 0 H.history H.radius pos).1
  unfold adjacent
  rw [ConditionalSlot.fixed]
  exact Lax641446.ScoreIntegrals.condition _ _ (fun _ => AdjacentNoise.score_m H P _ _)

variable {I : Type} {bits : Formula → ℕ} (F : Formula) {M : Tests (bits F)}
    (V : Menu (Option I) bits k) (ix : Mode M → I)

instance mainFinite (z : Seed V (Copies H.history) F) : IsFiniteMeasure (main F V ix H z) := by
  have pos := fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1
  have := (Lax641446.HistoryNoise.support (M:=M) k 0 H.history H.radius pos).1
  unfold main
  infer_instance

instance forcedFinite (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {n : ℕ} (pos : 0<n) (slot : Fin n → Fin s.count) (req : Request M) (z : Seed V (Copies H.history) F) :
    IsFiniteMeasure (forced F V ix H pre s post eq pos slot req z) := by
  unfold forced
  infer_instance

theorem localCost [Fintype I] (P : Sampler M k) (h : Correct F V ix P)
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice)
    (split : H.choices.reverse=before++S::later) (form : Form M) :
    Splits (stage H (original H P) before S later form)
      (fun z => stage H (given H F V ix z) before S later form) := by
  let pre := before.map live
  let post := later.map live
  let s := live S
  let J := 2^(endSize k 0 pre)
  have paid := Lax641446.FundedHistory.at_stage H before S later split
  have small : S.batch≤s.count := by have f := paid.fits; change S.batch≤S.slots/2; omega
  have eq : H.history=pre++s::post := by simp [Plan.history,split,pre,post,s]
  have orig := Lax641446.ConditionalHistory.original F V ix H P h
  dsimp only [pre,post,s] at eq small
  rcases form with _|(dropBatch|req)
  · have cnt : S.batch+(S.slots/2-S.batch)=s.count := by change _=S.slots/2; change S.batch≤S.slots/2 at small; omega
    dsimp only [s] at cnt
    have measured := (HistoryMarks.released H P pre s post eq _ _ cnt).1
    have markedPos : 0 < U.marked J S := lt_min U.p_pos (mul_pos (by exact_mod_cast U.delta_pos) (by
      unfold Parameters.matchRate Parameters.families
      have hp : 0<(S.replacement:ℝ) := by exact_mod_cast paid.rate_pos
      have hm : 0<(U.modes:ℝ) := by exact_mod_cast U.modes_pos
      positivity))
    simp only [Lax641446.HistoryPrices.stage,dif_pos eq,dif_pos cnt,Lax641446.HistoryPrices.original,given,orig]
    exact Lax641446.ScoreIntegrals.scale (Lax641446.SplitPrices.variation H P pre.length _ measured (main F V ix H)) _ (div_nonneg U.T_pos.le markedPos.le)
  · simp only [Lax641446.HistoryPrices.stage,dif_pos eq,dif_pos small,Lax641446.HistoryPrices.original,given,orig]
    exact Lax641446.ScoreIntegrals.scale (Lax641446.SplitPrices.projected H P pre s post eq (if dropBatch then some (Lax641446.ProjectionBudget.subbatch S small) else none) (main F V ix H)) _ (mul_nonneg U.T_pos.le (Nat.cast_nonneg _))
  · have all : 0<Lax641446.ForcedBudget.count S req ∧ Lax641446.ForcedBudget.count S req≤s.count := by
      cases req
      · exact ⟨paid.batch_pos.trans_le small,le_rfl⟩
      · exact ⟨paid.batch_pos,small⟩
    have good : 0<Lax641446.ForcedBudget.allowance U J S req := by
      have hs : 0<(S.scale:ℝ) := by exact_mod_cast paid.scale_pos
      cases req
      · exact mul_pos (mul_pos U.e_pos U.p_pos) (sq_pos_of_pos hs)
      · exact div_pos (mul_pos hs U.delta_pos) (by positivity)
    dsimp only [s] at all
    have rebuilt := Lax641446.ConditionalHistory.rebuilt F V ix H P h pre s post eq all.1
      (fun i => i.castLE all.2) req
    dsimp only [pre,s,post] at rebuilt
    simp only [Lax641446.HistoryPrices.stage,dif_pos eq,dif_pos all,Lax641446.HistoryPrices.original,given,rebuilt]
    exact Lax641446.ScoreIntegrals.scale (smoothed H P pre.length (forced F V ix H pre s post eq all.1 (fun i => i.castLE all.2) req)) _ (div_nonneg U.T_pos.le good.le)

/--
---
conclusion: Lax641446.SplitPrices.costs
---
Use the common array for all forms. The independent noise
comparisons and the reserve replacements average separately.
Linearity then gives the total identity with one measure per seed.
-/
theorem costs [Fintype I] (P : Sampler M k) (h : Correct F V ix P) :
    Splits (total H (original H P)) (fun z => total H (given H F V ix z)) := by
  unfold total
  refine ScoreIntegrals.add (Lax641446.ScoreIntegrals.sum _ _ ?_)
    (ScoreIntegrals.add ?_ (Lax641446.ScoreIntegrals.sum _ _ ?_))
  · intro i
    simp only [Lax641446.HistoryPrices.original,given,Lax641446.ConditionalHistory.original F V ix H P h]
    exact prior H P i _
  · simp only [Lax641446.HistoryPrices.original,given,Lax641446.ConditionalHistory.original F V ix H P h]
    exact Lax641446.SplitPrices.variation H P _ _ (fun _ => MeasurableSet.univ) _
  · intro i
    apply localCost H F V ix P h
    simp only [before,choice,afterStage,List.getElem_cons_drop,List.take_append_drop]

end
end Lax641446Proofs.SplitPrices
