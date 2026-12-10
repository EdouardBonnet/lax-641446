import Lax641446.ForcedHistory

/-!
---
title: The funded forced comparisons at every sampled stage
type: theorem
---
A shared comparison chooses among all unfrozen slots. The two
endpoints of every mode choose among the tested slots and sample an
independent uniform descriptor. The funded weights control both the
truth cost and the smoothed lookup differences for the rebuilt laws.
-/
namespace Lax641446.ForcedBudget
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreHistory Lax641446.ExteriorSelection
open Lax641446.PresentedTrials Lax641446.RoundedScores Lax641446.ForcedHistory Lax641446.AdjacentNoise
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}
def count (S : StageChoice) : Request M → ℕ
  | none => S.slots/2
  | some _ => S.batch
def allowance (U : Parameters) (J : ℕ) (S : StageChoice) : Request M → ℝ
  | none => U.e*U.p*(S.scale:ℝ)^2
  | some _ => (S.scale:ℝ)*U.Δ/(2:ℝ)^J

axiom stage (H : Plan U k) (P : Sampler M k) (before : List StageChoice) (S : StageChoice)
    (later : List StageChoice) (split : H.choices.reverse=before++S::later) (req : Request M)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : ∀ t∈[before.length,before.length+1], bound H.history (live S)+Lax641446.HistoryNoise.budget H.history H.radius t≤R) :
    let pre := before.map live
    let j := before.length
    let θ := allowance U (2^(endSize k 0 pre)) S req
    ∃ (eq : H.history=pre++live S::later.map live) (nonempty : 0<count S req) (size : count S req≤(live S).count) (V : Scheme b a),
      let Q := law H P pre (live S) (later.map live) eq nonempty (fun i => i.castLE size) req
      0<θ ∧ V.bounded R ∧ V.raw (fun _ _ => 1)=U.T/θ ∧ (∀ w, V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
        ∀ h : Score b → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤U.T*ν →
          (∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ θ*ν

end
end Lax641446.ForcedBudget
