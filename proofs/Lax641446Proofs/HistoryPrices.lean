import Lax641446.HistoryPrices
import Lax641446Proofs.HistoryVariation
import Lax641446Proofs.HistoryProjection

namespace Lax641446Proofs.HistoryPrices
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.RoundedScores
open Lax641446.CumulativeComparison Lax641446.HistoryProjection Lax641446.HistoryVariation
open Lax641446.ScoreIntegrals Lax641446.AdjacentNoise Lax641446.CellSmoothing
open Lax641446.ForcedHistory Lax641446.StageComparisons Lax641446.FiniteLaws
open Lax641446.FormulaComparisons Lax641446.ComparisonTemplates
open scoped Classical
noncomputable section
open Lax641446.HistoryPrices
set_option backward.isDefEq.respectTransparency false

variable {b k : ℕ} {M : Tests b} {U : Parameters} (H : Plan U k)

theorem lookup {X : Type} [MeasurableSpace X] {n : ℕ}
    {c : X → Fin n} {v : X → Vec n} (mc : Measurable c) (mv : Measurable v) :
    Measurable (fun x => v x (c x)) :=
  (show Measurable (fun z : Fin n × Vec n => z.2 z.1) from
    measurable_from_prod_countable_right measurable_pi_apply).comp (mc.prodMk mv)

instance cellFinite (j : ℕ) : IsFiniteMeasure (cellNoise H j) := by
  have pos := ((Lax641446.FundedHistory.stages H).2.2.2 (j+1)).1
  have := (Lax641446.VariationMeasure.half_law _ pos).1
  have := (Lax641446.CellSmoothing.product (cells H j-1) _ pos).1
  unfold cellNoise
  infer_instance

instance projectFinite (pre : List Stage) (s : Stage) : IsFiniteMeasure (projectNoise H pre s) := by
  have pos := fun j => ((Lax641446.FundedHistory.stages H).2.2.2 j).1
  have := (Lax641446.VariationMeasure.full_law _ (pos pre.length)).1
  have := (Lax641446.CellSmoothing.product (2^(endSize k 0 pre)-1) _ (pos pre.length)).1
  have := (Lax641446.CellSmoothing.product (2^(nextSize k (endSize k 0 pre) s)) _ (pos (pre.length+1))).1
  unfold projectNoise Lax641446.ProjectionComparisons.noise
  infer_instance

/--
---
conclusion: Lax641446.HistoryPrices.cell_measurable
---
Insert the signed derivative variable into the other noise
coordinates. Each assignment reads one measurably selected
coordinate and adds it to its preceding score.
-/
theorem cell_measurable (P : Sampler M k) (j : ℕ) (i : Fin (cells H j-1+1)) (side : Bool) :
    Measurable (cellEnd H (M:=M) j i side) := by
  have ins := CellSmoothing.insert_m i
  have adj : Measurable (Function.uncurry (adjust H (M:=M) j)) := by
    apply measurable_pi_lambda
    intro w
    have mb : Measurable (second (M:=M) (k:=k) H.history j) := CumulativeComparison.measurable_pair H P j true
    exact (((measurable_pi_apply w).comp mb).comp measurable_fst).add
      (lookup ((HistoryVariation.cell_m (M:=M) H j w).comp measurable_fst) measurable_snd)
  cases side
  · exact adj.comp (measurable_fst.prodMk (ins.comp measurable_snd))
  · exact adj.comp (measurable_fst.prodMk (ins.comp ((measurable_fst.neg.prodMk measurable_snd).comp measurable_snd)))

/--
---
conclusion: Lax641446.HistoryPrices.projection_measurable
---
For the coarse endpoint use the parent label. For the fine
endpoint lift the parent noise to its children and add independent
child noise. Both are measurable finite-coordinate operations.
-/
theorem projection_measurable (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count)))
    (i : Fin (2^(endSize k 0 pre)-1+1)) (side : Bool) :
    Measurable (projectEnd H (M:=M) pre s post eq erased i side) := by
  let π := parentIndex k pre s
  have f := HistoryProjection.facts H P pre s post eq erased le_rfl
  have r : Measurable (fun z : Space H M × Coordinates k pre s =>
      i.insertNth (α:=fun _ => ℝ) z.2.1 z.2.2.1) :=
    (CellSmoothing.insert_m i).comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  apply measurable_pi_lambda
  intro w
  cases side
  · have lft : Measurable (Lax641446.ProjectedGradients.liftCells π) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (π j)
    exact (((measurable_pi_apply w).comp (HistoryProjection.base_m H P pre.length (pre.length+1))).comp
      measurable_fst).add (lookup ((f.2.1 w).comp measurable_fst)
        ((lft.comp r).add (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  · exact (((measurable_pi_apply w).comp f.1).comp measurable_fst).add
      (lookup (((measurable_of_finite π).comp (f.2.1 w)).comp measurable_fst) r)

end
end Lax641446Proofs.HistoryPrices
