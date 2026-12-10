import Lax641446.ExteriorHistories
import Lax641446.ForcedDecrease

/-!
---
title: A common signed coarse background for every forced mode
type: construction
---
Record the omitted-slot coarse score, including the preceding smoothing
noise, and the reference sign on every assignment. On either endpoint of
every mode the actual coarse lookup is the corresponding endpoint
evaluated on this pair. The marginal on coarse scores is the same
deleted-score law used in the amplitude response.
-/
namespace Lax641446.SignedBackground
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScoreCells
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.ForcedPathLaw
open Lax641446.HistoryNoise Lax641446.FiniteWeights Lax641446.PrimaryHistories
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

abbrev State (b : ℕ) := Score b × Predicate b
theorem population (D : Test H M) (i : Fin D.count) : D.stage.count-1+1=D.stage.count := by
  have hi := (D.slot i).isLt
  omega

def state (D : Test H M) (σ : History H M → Descriptor D) (i : Fin D.count) (x : History H M) (r : Noise k 0 H.history) : State b :=
  let t := Lax641446.CoarseBackground.deleted Fin.elim0 D.pre D.stage D.post (0 : Score b) (population D i)
    ((D.slot i).cast (population D i).symm) (D.split ▸ x.2,D.split ▸ r)
  let z := Lax641446.HistorySplit.split 0 D.pre (D.stage::D.post) (D.split ▸ x.2)
  (start 0 H.history x.1+t.1,fun w => σ x (cell (ending Fin.elim0 D.pre z.1) w))

def kernel (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (x : Labels b k H.history) : Measure (State b) :=
  (((Lax641446.ExteriorHistories.law H P x).prod D.indexLaw).prod (noiseLaw k 0 H.history H.radius)).map
    (fun z => state D σ z.1.2 z.1.1 z.2)

def value (s : ℝ) (h : Score b → Bool) (m : Mode M) (side : Bool) (z : State b) (e : Data b) :=
  indicator (h (fun w => let ep := endpoints M m (z.2 w) e w; z.1 w+s*(if side then ep.2 else ep.1)))

axiom endpoint (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (h : Score b → Bool)
    (x : Lax641446.ForcedPathLaw.Sample D) (side : Bool) :
    Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x (if side then 1 else 0)=
      ∫ r, value D.stage.scale h m side (state D σ x.1.2 x.1.1 r) (Lax641446.PrimitivePrograms.pairEval x.2.1,x.2.2) ∂noiseLaw k 0 H.history H.radius

axiom marginal (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (x : Labels b k H.history) :
    IsProbabilityMeasure (kernel D P σ x) ∧ MeasurePreserving Prod.fst (kernel D P σ x) (Lax641446.SharedLookupKernel.backgroundLaw D P x)

end
end Lax641446.SignedBackground
