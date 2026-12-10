import Lax641446.HistoryNoise
import Lax641446.PresentedForcing

/-!
---
title: The shared amplitude projection in the processed score history
type: lemma
---
Insert the same primary program with two different amplitudes into
one active slot. A replacement preserves both the refined partition
and the entire processed score. Consequently the ordinary centered
amplitude response is the forced shared response times the shared probability.
-/
namespace Lax641446.HistoryAmplitudes
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.ScoreHistory Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.PresentedForcing
open Lax641446.ScorePathMenu Lax641446.FiniteWeights Lax641446.PrimaryScoreLaw
noncomputable section
open scoped Classical
variable {b k l : ℕ} {M : Tests b}

def insertTrial (j : Stage) (x : Batch M k l j) (i : Fin j.count) (p : Program b k) (a : ℝ)
    (z : Trial M k (2^l)) : Batch M k l j :=
  Function.update x i ((p,a),z)

structure Context (M : Tests b) (k l : ℕ) (j : Stage) (js : List Stage) where
  old : Names b l
  background : Score b
  batch : Batch M k l j
  slot : Fin j.count
  program : Program b k
  later : World M k (nextSize k l j) js
  noise : Noise k l (j::js)
  processed : ℕ
  level : ℕ

variable {j : Stage} {js : List Stage}
def Context.score (E : Context M k l j js) (a : ℝ) (z : Trial M k (2^l)) : Score b :=
  let x : World M k l (j::js) := (insertTrial j E.batch E.slot E.program a z,E.later)
  E.background + after E.old (j::js) (E.processed+1) x + shift E.old (j::js) E.level x E.noise

axiom replaced (E : Context M k l j js) (a c : ℝ) (tag : Tag M (2^l)) (z : Fresh b k) :
    E.score a (some tag,z) = E.score c (some tag,z)

def Context.ordinary (E : Context M k l j js) (P : Sampler M k) (H : Score b → Bool) (a : ℝ) :=
  ∫ z, indicator (H (E.score a z)) ∂trialLaw P (2^l) j.rate j.lower j.upper
def Context.shared (E : Context M k l j js) (P : Sampler M k) (H : Score b → Bool) (a : ℝ) :=
  ∫ z, indicator (H (E.score a (none,z))) ∂freshLaw P (chosen (J:=2^l) none)

axiom centered (E : Context M k l j js) (P : Sampler M k) (H : Score b → Bool) (mH : Measurable H) (a : ℝ) :
    E.ordinary P H a - (∫ c, E.ordinary P H c ∂amplitude) =
      (1-j.rate)*(E.shared P H a - ∫ c, E.shared P H c ∂amplitude)

end
end Lax641446.HistoryAmplitudes
