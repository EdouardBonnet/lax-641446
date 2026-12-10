import Lax641446.HistoryVariation
import Lax641446.MarkedTrials
import Lax641446.WeightedComparison

/-!
---
title: Funded marked-cell comparisons on the complete score history
type: construction
---
Extract the actual batch from a chosen stage of the complete history.
The cell at that level decides every empirical marking test. The
probability of marking a witness therefore agrees exactly with its
probability in the independent labelled batch.
-/
namespace Lax641446.HistoryMarks
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.HistoryVariation
open Lax641446.PrimitiveFamily Lax641446.MarkedTrials Lax641446.ScorePathMenu Lax641446.WidthThreshold
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

def pick : (l : ℕ) → (pre : List Stage) → (s : Stage) → (post : List Stage) →
    World M k l (pre++s::post) → Batch M k (endSize k l pre) s
  | _, [], _, _, x => x.1
  | l, q::qs, s, post, x => pick (nextSize k l q) qs s post x.2

def previous : {l : ℕ} → Names b l → (pre : List Stage) → (s : Stage) → (post : List Stage) →
    World M k l (pre++s::post) → Names b (endSize k l pre)
  | _, o, [], _, _, _ => o
  | _, o, _::qs, s, post, x => previous (nextNames o x.1) qs s post x.2

axiom batch_marginal (P : Sampler M k) (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) :
    MeasurePreserving (pick (M:=M) (k:=k) l pre s post) (worldLaw P l (pre++s::post)) (batchLaw P (endSize k l pre) s)

def coordinate {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (x : WorldPair M k js) := pick 0 pre s post (eq ▸ x.1.2)

def active (H : Plan U k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    (n r : ℕ) (cnt : n+r=s.count) (i : Fin (Lax641446.HistoryVariation.cells H pre.length-1+1)) : Set (WorldPair M k H.history) :=
  {z | ∃ w : Assignment b, label H pre.length z w=i ∧
    (fun t => coordinate pre s post eq z (t.cast cnt))∈marked M k (2^(endSize k 0 pre)) n r s.rate w}

axiom compare (H : Plan U k) (P : Sampler M k) (D : BitSystem b) (same : M.system=system D)
    (before : List StageChoice) (S : StageChoice) (later : List StageChoice) (split : H.choices.reverse=before++S::later)
    (hm : U.modes=modes M) (hp : U.p=M.p) (hu : U.least≤1) (floor : ∀ v, 0<target M v → U.least≤target M v)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H before.length⌉₊:ℝ)+H.radius (before.length+1)≤R) :
    let J := 2^(endSize k 0 (before.map live))
    let c := U.T/U.marked J S
    ∃ (eq : H.history=before.map live++live S::later.map live) (cnt : S.batch+(S.slots/2-S.batch)=(live S).count)
      (V : Scheme b a), V.bounded R ∧ V.raw (fun _ _ => 1)≤c*Lax641446.HistoryVariation.cells H before.length*(15/(8*H.radius (before.length+1))) ∧
      (∀ w, Perfect D w → V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*variation H P (before.map live).length (active H (before.map live) (live S) (later.map live) eq _ _ cnt) h ≤
            V.raw (fun X Y => disagree (h X) (h Y))

end
end Lax641446.HistoryMarks
