import Lax641446.ScoreIntegrals

/-!
---
title: The weighted integrals of all comparison forms except refresh
type: theorem
---
Keep the underlying history measures as arguments. All the fixed
weights, subbatch indices and independent smoothing laws stay the
same when conditioning on a public array. The separate refresh
comparison already has a direct finite reader.
-/
namespace Lax641446.HistoryPrices
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.RoundedScores
open Lax641446.CumulativeComparison Lax641446.HistoryProjection Lax641446.HistoryVariation
open Lax641446.ScoreIntegrals Lax641446.AdjacentNoise Lax641446.CellSmoothing
open Lax641446.ForcedHistory Lax641446.StageComparisons Lax641446.FiniteLaws
open Lax641446.FormulaComparisons Lax641446.ComparisonTemplates
open scoped Classical
noncomputable section

variable {b k : ℕ} {M : Tests b} {U : Parameters} (H : Plan U k)

abbrev Space (H : Plan U k) (M : Tests b) := WorldPair M k H.history

structure Laws (H : Plan U k) (M : Tests b) where
  ordinary : Measure (Space H M)
  changed : ∀ (pre : List Stage) (s : Stage) (post : List Stage) (_ : H.history=pre++s::post)
    {n : ℕ} (_ : 0<n) (_ : Fin n → Fin s.count) (_ : Request M), Measure (History M k H.history)

def original (P : Sampler M k) : Laws H M :=
  ⟨Lax641446.CumulativeComparison.law H P,fun pre s post e _ pos slot req =>
    Lax641446.ForcedHistory.law H P pre s post e pos slot req⟩

def cumulative (j : ℕ) (μ : Measure (Space H M)) : Cost b :=
  fun g => weight U * ∫ z, g (first H.history z) (second H.history j z) ∂μ

def cellEnd (j : ℕ) (i : Fin (cells H j-1+1)) (side : Bool)
    (z : Space H M × ℝ × Vec (cells H j-1)) : Score b :=
  adjust H j z.1 (i.insertNth (if side then -z.2.1 else z.2.1) z.2.2)

def cellNoise (j : ℕ) :=
  (Lax641446.VariationMeasure.half (H.radius (j+1))).prod
    (Lax641446.CellSmoothing.law (cells H j-1) (H.radius (j+1)))

def variationCost (j : ℕ) (marks : Fin (cells H j-1+1) → Set (Space H M))
    (μ : Measure (Space H M)) : Cost b :=
  fun g => ∑ i, value ((μ.restrict (marks i)).prod (cellNoise H j)) (cellEnd H j i) g

abbrev Coordinates (k : ℕ) (pre : List Stage) (s : Stage) :=
  Lax641446.ProjectionComparisons.Noises (2^(endSize k 0 pre)-1) (2^(nextSize k (endSize k 0 pre) s))

def projectEnd (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    (erased : Option (Finset (Fin s.count))) (i : Fin (2^(endSize k 0 pre)-1+1)) (side : Bool)
    (z : Space H M × Coordinates k pre s) : Score b :=
  let a := i.insertNth (α:=fun _ => ℝ) z.2.1 z.2.2.1
  let c := refined H.history pre s post eq z.1
  let π := parentIndex k pre s
  if side then fun w => coarse H.history pre s post eq erased z.1 w+a (π (c w))
  else fun w => base H.history pre.length (pre.length+1) z.1 w+(Lax641446.ProjectedGradients.liftCells π a+z.2.2.2) (c w)

def projectNoise (pre : List Stage) (s : Stage) :=
  Lax641446.ProjectionComparisons.noise (2^(endSize k 0 pre)-1) (2^(nextSize k (endSize k 0 pre) s))
    (H.radius pre.length) (H.radius (pre.length+1))

def projection (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    (erased : Option (Finset (Fin s.count))) (μ : Measure (Space H M)) : Cost b :=
  fun g => ∑ i, value (μ.prod (projectNoise H pre s)) (projectEnd H pre s post eq erased i) g

def adjacent (j : ℕ) (μ : Measure (History M k H.history)) : Cost b :=
  value (μ.prod (Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius))
    (fun side => score H.history j (if side then j+1 else j))

def stage (L : Laws H M) (before : List StageChoice) (S : StageChoice) (later : List StageChoice)
    (form : Form M) : Cost b :=
  let pre := before.map live
  let s := live S
  let post := later.map live
  let J := 2^(endSize k 0 pre)
  if eq : H.history=pre++s::post then
    match form with
    | none =>
      if cnt : S.batch+(S.slots/2-S.batch)=s.count then
        fun g => U.T/U.marked J S * variationCost H pre.length
          (Lax641446.HistoryMarks.active H pre s post eq _ _ cnt) L.ordinary g
      else 0
    | some (.inl dropBatch) =>
      if small : S.batch≤s.count then
        let erased := if dropBatch then some (Lax641446.ProjectionBudget.subbatch S small) else none
        fun g => U.T*U.stages * projection H pre s post eq erased L.ordinary g
      else 0
    | some (.inr req) =>
      if valid : 0<Lax641446.ForcedBudget.count S req ∧ Lax641446.ForcedBudget.count S req≤s.count then
        fun g => U.T/Lax641446.ForcedBudget.allowance U J S req *
          adjacent H pre.length (L.changed pre s post eq valid.1 (fun i => i.castLE valid.2) req) g
      else 0
  else 0

def total (L : Laws H M) : Cost b := fun g =>
  (∑ j : Fin U.stages, cumulative H j L.ordinary g) +
    (variationCost H (U.stages-1) (fun _ => Set.univ) L.ordinary g +
      ∑ i : Fin U.stages × Form M, stage H L (before H i.1) (choice H i.1) (afterStage H i.1) i.2 g)

def Accounts {a : ℕ} (V : Scheme b a) (K : Cost b) := ∀ g, Test g → V.raw g=K g

axiom cell_measurable (P : Sampler M k) (j : ℕ) (i : Fin (cells H j-1+1)) (side : Bool) :
    Measurable (cellEnd H (M:=M) j i side)

axiom projection_measurable (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count)))
    (i : Fin (2^(endSize k 0 pre)-1+1)) (side : Bool) :
    Measurable (projectEnd H (M:=M) pre s post eq erased i side)

end
end Lax641446.HistoryPrices
