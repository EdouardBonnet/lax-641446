import Lax641446.ProjectionComparisons
import Lax641446.HistorySplit
import Lax641446.HistoryMarks

/-!
---
title: Projected gradient comparisons on the sampled histories
type: construction
---
Remove the noise at the parent level and draw it from the derivative
measure for its distinguished coordinate. Both comparisons use this
same parent noise and draw fresh child noise for the updated score.
Their coarse scores are the previous score and the updated score with
the tested subbatch deleted.
-/
namespace Lax641446.HistoryProjection
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores
open Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.CellSmoothing
open Lax641446.ProjectedGradients
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

def prefixShift (js : List Stage) : ℕ → WorldPair M k js → Score b
  | 0, _ => 0
  | t+1, z => Lax641446.HistoryNoise.shift Fin.elim0 js t z.1.2 z.2

def base (js : List Stage) (j t : ℕ) (z : WorldPair M k js) : Score b :=
  Lax641446.FrozenScoreExperiment.score Fin.elim0 js t z.1+prefixShift js j z

def extract (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (z : WorldPair M k js) :=
  let q := Lax641446.HistorySplit.split 0 pre (s::post) (eq ▸ z.1.2)
  (ending Fin.elim0 pre q.1,q.2.1)

def refined (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (z : WorldPair M k js) (w : Assignment b) :=
  let q := extract js pre s post eq z
  cell (nextNames q.1 q.2) w

def parentIndex (k : ℕ) (pre : List Stage) (s : Stage) (i : Fin (2^(nextSize k (endSize k 0 pre) s))) :
    Fin ((2^(endSize k 0 pre))-1+1) :=
  (parent (endSize k 0 pre) s.count k i).cast (by have h : 0<2^(endSize k 0 pre) := Nat.pow_pos (by decide); omega)

def coarse (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (erased : Option (Finset (Fin s.count)))
    (z : WorldPair M k js) : Score b := match erased with
  | none => base js pre.length pre.length z
  | some d => let q := extract js pre s post eq z
              base js pre.length (pre.length+1) z-selected q.1 s true d q.2

def defect (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (erased : Option (Finset (Fin s.count)))
    (η ξ : ℝ) (h : Score b → Bool) (z : WorldPair M k js) :=
  let c := refined js pre s post eq z
  let π := parentIndex k pre s
  let F := fun v : Vec (2^(nextSize k (endSize k 0 pre) s)) => indicator (h (fun w => base js pre.length (pre.length+1) z w+v (c w)))
  let G := fun r : Vec ((2^(endSize k 0 pre))-1+1) => indicator (h (fun w => coarse js pre s post eq erased z w+r (π (c w))))
  ∑ i, |(∑ j, if π j=i then gradient ξ (earlier π η F) 0 j else 0)-gradient η G 0 i|

def displacement (p : ℝ) (m : ℕ) (s : Stage) : Option (Finset (Fin s.count)) → ℝ
  | none => allocation p m s
  | some d => d.card*|s.scale|

def limit (H : Plan U k) (j : ℕ) (s : Stage) :=
  2*(H.history.map (fun q => (q.count:ℝ)*|q.scale|)).sum +
    (match j with | 0 => 0 | i+1 => Lax641446.HistoryNoise.budget H.history H.radius i) +
    s.count*|s.scale|+H.radius j+H.radius (j+1)

axiom compare (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count))) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : limit H pre.length s≤R) :
    let j := pre.length
    let Λ := (2^(endSize k 0 pre):ℕ)*(15/(8*H.radius j))
    ∃ V : Scheme b a, V.bounded R ∧ V.raw (fun _ _ => 1)=Λ ∧
      (∀ w, V.raw (fun X Y => |X w-Y w|)≤Λ*(displacement U.p U.stages s erased+H.radius (j+1))) ∧
      ∀ h : Score b → Bool, Measurable h →
        (∫ z, defect H.history pre s post eq erased (H.radius j) (H.radius (j+1)) h z ∂Lax641446.CumulativeComparison.law H P)≤V.raw (fun X Y => disagree (h X) (h Y))

end
end Lax641446.HistoryProjection
