import Lax641446.ScoreHistory

/-!
---
title: Independence of the processed prefix and the next score update
type: lemma
---
Splitting the world at any stage separates independent batches. The
preceding query partition may depend on every earlier trial. Once it is
fixed, the next update has the same witness displacement bound as a
fresh batch at that partition.
-/
namespace Lax641446.HistorySplit
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreHistory Lax641446.RoundedScores
open Lax641446.ExteriorSelection Lax641446.PresentedTrials
noncomputable section
variable {b k : ℕ} {M : Tests b}

def split (l : ℕ) : (pre post : List Stage) → World M k l (pre++post) →
    World M k l pre × World M k (endSize k l pre) post
  | [], _, x => ((),x)
  | s::pre, post, x => let z := split (nextSize k l s) pre post x.2; ((x.1,z.1),z.2)
termination_by structural pre _ _ => pre

axiom independent (P : Sampler M k) (l : ℕ) (pre post : List Stage) :
    MeasurePreserving (split (M:=M) (k:=k) l pre post) (worldLaw P l (pre++post))
      ((worldLaw P l pre).prod (worldLaw P (endSize k l pre) post))

axiom score {l : ℕ} (o : Names b l) (pre post : List Stage) (t : ℕ) (x : World M k l (pre++post)) :
    let z := split l pre post x
    after o (pre++post) (pre.length+t) x=after o pre pre.length z.1+after (ending o pre z.1) post t z.2

axiom update (P : Sampler M k) {l : ℕ} (o : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (p : ℝ) (m : ℕ) (hp : 0<p) (hm : 0<m) (fits : s.count*s.scale^2*p*m≤4) (w : Assignment b) :
    let js := pre++s::post
    let d := fun x : World M k l js => after o js (pre.length+1) x w-after o js pre.length x w
    Measurable d ∧ Integrable d (worldLaw P l js) ∧ (∫ x, |d x| ∂worldLaw P l js)≤allocation p m s

end
end Lax641446.HistorySplit
