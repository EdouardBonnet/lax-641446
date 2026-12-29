import Lax641446.ForcedBudget
import Lax641446Proofs.ForcedHistory

namespace Lax641446Proofs.ForcedBudget
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreHistory Lax641446.ExteriorSelection
open Lax641446.PresentedTrials Lax641446.RoundedScores Lax641446.ForcedHistory Lax641446.AdjacentNoise
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.ForcedBudget
open scoped Classical NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

theorem stage_raw (H : Plan U k) (P : Sampler M k) (before : List StageChoice) (S : StageChoice)
    (later : List StageChoice) (split : H.choices.reverse=before++S::later) (req : Request M)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : ∀ t∈[before.length,before.length+1], bound H.history (live S)+Lax641446.HistoryNoise.budget H.history H.radius t≤R) :
    let pre := before.map live
    let j := before.length
    let θ := allowance U (2^(endSize k 0 pre)) S req
    ∃ (eq : H.history=pre++live S::later.map live) (nonempty : 0<count S req) (size : count S req≤(live S).count) (V : Scheme b a),
      let Q := law H P pre (live S) (later.map live) eq nonempty (fun i => i.castLE size) req
      Lax641446.HistoryPrices.Accounts V
        (fun g => U.T/θ * Lax641446.HistoryPrices.adjacent H pre.length Q g) ∧
      0<θ ∧ V.bounded R ∧ V.raw (fun _ _ => 1)=U.T/θ ∧ (∀ w, V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
        ∀ h : Score b → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤U.T*ν →
          (∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ θ*ν := by
  let pre := before.map live
  let J := 2^(endSize k 0 pre)
  let θ := allowance U J S req
  have paid := Lax641446Proofs.FundedHistory.at_stage H before S later split
  have fits : S.batch≤S.slots/2 := by have h := paid.fits; omega
  have all : 0<count S req ∧ count S req≤(live S).count := by
    cases req with
    | none => exact ⟨paid.batch_pos.trans_le fits,le_rfl⟩
    | some _ => exact ⟨paid.batch_pos,fits⟩
  have good : 0<θ ∧ U.T/θ*(S.noise:ℝ)≤U.budget := by
    have hs : 0<(S.scale:ℝ) := by exact_mod_cast paid.scale_pos
    cases req with
    | none => exact ⟨mul_pos (mul_pos U.e_pos U.p_pos) (sq_pos_of_pos hs),paid.shared_cost⟩
    | some _ => exact ⟨div_pos (mul_pos hs U.delta_pos) (by positivity),paid.endpoint_cost⟩
  have eq : H.history=pre++live S::later.map live := by simp [Plan.history,pre,split]
  let W : ℝ≥0 := ⟨U.T/θ,(div_pos U.T_pos good.1).le⟩
  let pick := fun i : Fin (count S req) => i.castLE all.2
  have rad : H.radius (before.length+1)=(S.noise:ℝ) := by simp [Plan.radius,split]
  obtain ⟨V,rep,bd,mass,cost,low⟩ := Lax641446Proofs.ForcedHistory.comparison_raw H P pre (live S) (later.map live) eq all.1 pick req a R fit
    (by simpa only [pre,List.length_map] using room) W
  refine ⟨eq,all.1,all.2,V,rep,good.1,bd,mass,?_,?_⟩
  · intro w
    refine (cost w).trans ?_
    change U.T/θ*H.radius (pre.length+1)≤U.budget
    rw [show pre.length=before.length by simp [pre],rad]; exact good.2
  · intro h mh ν cut
    have cmp := (low h mh).trans cut
    let Q := law H P pre (live S) (later.map live) eq all.1 pick req
    let v := ∫ x, |average H before.length before.length h x-average H before.length (before.length+1) h x| ∂Q
    change v≤θ*ν
    rw [show pre.length=before.length by simp [pre]] at cmp
    change U.T/θ*v ≤ U.T*ν at cmp
    rw [div_mul_eq_mul_div,div_le_iff₀ good.1] at cmp
    apply (mul_le_mul_iff_right₀ U.T_pos).mp
    linarith only [cmp]

/--
---
conclusion: Lax641446.ForcedBudget.stage
---
The stage's active half contains the entire tested subbatch. Draw an
index uniformly in the specified range. The new smoothing radius is
the noise assigned at precisely this stage. Multiplying by either
prescribed weight gives the funded truth bound. Dividing a low
lookup cost by that positive weight gives the required error scale.
-/
theorem stage (H : Plan U k) (P : Sampler M k) (before : List StageChoice) (S : StageChoice)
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
          (∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ θ*ν := by
  obtain ⟨eq,pos,size,V,_,rest⟩ := stage_raw H P before S later split req a R fit room
  exact ⟨eq,pos,size,V,rest⟩

end
end Lax641446Proofs.ForcedBudget
