import Lax641446.AdjacentNoise
import Lax641446.HistoryMarks

/-!
---
title: The shared and fixed-endpoint laws on the rebuilt history
type: construction
---
Choose a slot uniformly from the indicated part of the current batch.
Keep its primary program and amplitude. Replace only its trial by a
shared tag or by the selected mode at a fixed endpoint, with independent
fresh data, uniform descriptor and positive orientation. Recompute the
actual score and query partitions from this modified history.
-/
namespace Lax641446.ForcedHistory
open MeasureTheory Lax641446.ScoreHistory Lax641446.FundedHistory Lax641446.ScoreFunding Lax641446.ScoreKeys
open Lax641446.PresentedTrials Lax641446.PresentedForcing Lax641446.ExteriorSelection Lax641446.ScorePathMenu
open Lax641446.RoundedScores Lax641446.AdjacentNoise Lax641446.HistoryMarks Lax641446.PrimaryScoreLaw
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights
open scoped Classical NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

abbrev Request (M : Tests b) := Option (Mode M × Bool)
def mode (req : Request M) : Mode M := req.elim (chosen (J:=0) none) Prod.fst
def force (req : Request M) {J : ℕ} (descriptor : Fin J → Bool) (y : Fresh b k) : Trial M k J :=
  match req with
  | none => (none,y)
  | some (m,side) => (some (m,descriptor,true),y.1,y.2.1,if side then 1 else 0)

def changeTrial : (l : ℕ) → (pre : List Stage) → (s : Stage) → (post : List Stage) →
    (i : Fin s.count) → Trial M k (2^(endSize k l pre)) →
    World M k l (pre++s::post) → World M k l (pre++s::post)
  | _, [], _, _, i, trial, x => (Function.update x.1 i ((x.1 i).1,trial),x.2)
  | l, q::qs, s, post, i, trial, x => (x.1,changeTrial (nextSize k l q) qs s post i trial x.2)

abbrev Draw (M : Tests b) (k N J : ℕ) (js : List Stage) := (History M k js × Fin N) × (Fin J → Bool) × Fresh b k

def trialLaw (P : Sampler M k) (js : List Stage) (req : Request M) (N J : ℕ) (pos : 0<N) :=
  ((Lax641446.FrozenScoreExperiment.law P 0 js).prod (pmf (Lax641446.FourCalibration.uniform (Fin N) ⟨⟨0,pos⟩⟩)).toMeasure).prod
    ((pmf (Lax641446.FourCalibration.uniform (Fin J → Bool) inferInstance)).toMeasure.prod (freshLaw P (mode req)))

def rebuild {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    {N : ℕ} (slot : Fin N → Fin s.count) (req : Request M) (z : Draw M k N (2^(endSize k 0 pre)) js) : History M k js :=
  (z.1.1.1,eq.symm ▸ changeTrial 0 pre s post (slot z.1.2) (force req z.2.1 z.2.2) (eq ▸ z.1.1.2))

def law (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M) :=
  (trialLaw P H.history req N (2^(endSize k 0 pre)) pos).map (rebuild pre s post eq slot req)

def bound (js : List Stage) (s : Stage) := 2*(js.map (fun j => (j.count:ℝ)*|j.scale|)).sum+2*|s.scale|

axiom distribution (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M) :
    let Q := law H P pre s post eq pos slot req
    MeasurePreserving (rebuild pre s post eq slot req) (trialLaw P H.history req N (2^(endSize k 0 pre)) pos) Q ∧
    IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, ∀ w, |Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history (pre.length+1) x w|≤bound H.history s

axiom comparison (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : ∀ t∈[pre.length,pre.length+1], bound H.history s+Lax641446.HistoryNoise.budget H.history H.radius t≤R) (c : ℝ≥0) :
    let j := pre.length
    let Q := law H P pre s post eq pos slot req
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)=c ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)≤c*H.radius (j+1)) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*(∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ S.raw (fun X Y => disagree (h X) (h Y))

end
end Lax641446.ForcedHistory
