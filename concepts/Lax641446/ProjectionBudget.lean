import Lax641446.HistoryProjection

/-!
---
title: Funding the two projected gradient comparisons
type: lemma
---
The previous score and the score with the tested subbatch deleted each
receive weight equal to the global cost threshold times the number of
stages. The two witness displacement estimates fit their allotted
budget at the actual preceding radius.
-/
namespace Lax641446.ProjectionBudget
open MeasureTheory Lax641446.ScoreHistory Lax641446.RoundedScores Lax641446.ScoreFunding
open Lax641446.FundedHistory Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.CumulativeComparison
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.HistoryProjection
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

def subbatch (S : StageChoice) (h : S.batch≤(live S).count) : Finset (Fin (live S).count) :=
  Finset.univ.map ⟨(fun i : Fin S.batch => i.castLE h),fun _ _ e => Fin.ext (congrArg (fun z : Fin (live S).count => z.val) e)⟩

axiom stage (H : Plan U k) (P : Sampler M k) (before : List StageChoice) (S : StageChoice) (later : List StageChoice)
    (split : H.choices.reverse=before++S::later) (dropBatch : Bool) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : limit H before.length (live S)≤R) :
    let pre := before.map live
    let j := before.length
    ∃ (eq : H.history=pre++live S::later.map live) (small : S.batch≤(live S).count) (V : Scheme b a),
      let erased := if dropBatch then some (subbatch S small) else none
      V.bounded R ∧ V.raw (fun _ _ => 1)=U.T*U.stages*((2^(endSize k 0 pre):ℕ)*(15/(8*H.radius j))) ∧
      (∀ w, V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
      ∀ h : Score b → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤U.T*ν →
        (∫ z, defect H.history pre (live S) (later.map live) eq erased (H.radius j) (H.radius (j+1)) h z ∂law H P)≤ν/U.stages

end
end Lax641446.ProjectionBudget
