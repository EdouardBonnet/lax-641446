import Lax641446.ProjectionBudget
import Lax641446Proofs.HistoryProjection
import Lax641446Proofs.WeightedComparison

namespace Lax641446Proofs.ProjectionBudget
open MeasureTheory Lax641446.ScoreHistory Lax641446.RoundedScores Lax641446.ScoreFunding
open Lax641446.FundedHistory Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.CumulativeComparison
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.HistoryProjection Lax641446.ProjectionBudget
open scoped Classical NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

private theorem preceding (H : Plan U k) (before : List StageChoice) (S : StageChoice) (later : List StageChoice)
    (split : H.choices.reverse=before++S::later) : H.radius before.length=((before.getLast?.map StageChoice.noise).getD H.initial:ℚ) := by
  cases h : before.length with
  | zero => have nil : before=[] := List.length_eq_zero_iff.mp h; simp [nil,Plan.radius]
  | succ n =>
    rw [Plan.radius,split,List.getElem?_append_left (by omega : n<before.length),List.getLast?_eq_getElem?,h,Nat.succ_sub_one]

theorem stage_raw (H : Plan U k) (P : Sampler M k) (before : List StageChoice) (S : StageChoice) (later : List StageChoice)
    (split : H.choices.reverse=before++S::later) (dropBatch : Bool) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : limit H before.length (live S)≤R) :
    let pre := before.map live
    let j := before.length
    ∃ (eq : H.history=pre++live S::later.map live) (small : S.batch≤(live S).count) (V : Scheme b a),
      let erased := if dropBatch then some (subbatch S small) else none
      Lax641446.HistoryPrices.Accounts V (fun g => U.T*U.stages *
        Lax641446.HistoryPrices.projection H pre (live S) (later.map live) eq erased (law H P) g) ∧
      V.bounded R ∧ V.raw (fun _ _ => 1)=U.T*U.stages*((2^(endSize k 0 pre):ℕ)*(15/(8*H.radius j))) ∧
      (∀ w, V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
      ∀ h : Score b → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤U.T*ν →
        (∫ z, defect H.history pre (live S) (later.map live) eq erased (H.radius j) (H.radius (j+1)) h z ∂law H P)≤ν/U.stages := by
  let pre := before.map live
  let j := before.length
  have len : pre.length=j := by simp [pre,j]
  let J := 2^(endSize k 0 pre)
  have eq : H.history=pre++live S::later.map live := by simp [Plan.history,pre,split]
  have paid := Lax641446Proofs.FundedHistory.at_stage H before S later split
  have small : S.batch≤(live S).count := by change S.batch≤S.slots/2; have f := paid.fits; omega
  let erased := if dropBatch then some (subbatch S small) else none
  obtain ⟨V,rep,bd,ms,tr,lo⟩ := Lax641446Proofs.HistoryProjection.compare_raw H P pre (live S) (later.map live) eq erased a R fit (len ▸ room)
  rw [len] at ms tr lo
  let W : ℝ≥0 := ⟨U.T*U.stages,mul_nonneg U.T_pos.le (Nat.cast_nonneg _)⟩
  let Q := Lax641446.WeightedComparison.scale V W
  have curr : H.radius (j+1)=(S.noise:ℝ) := by simp [j,Plan.radius,split]
  have par := preceding H before S later split
  have Λ : (J:ℝ)*(15/(8*H.radius j)) = 15*(J:ℝ)/(8*((before.getLast?.map StageChoice.noise).getD H.initial:ℚ)) := by rw [show H.radius j=_ from par]; ring
  refine ⟨eq,small,Q,?_,Lax641446Proofs.WeightedComparison.bounded V W R bd,?_,?_,?_⟩
  · intro g mg
    rw [Lax641446Proofs.WeightedComparison.raw,rep g mg]
    rfl
  · rw [Lax641446Proofs.WeightedComparison.raw,ms]; rfl
  · intro w
    rw [Lax641446Proofs.WeightedComparison.raw]
    apply (mul_le_mul_of_nonneg_left (tr w) W.coe_nonneg).trans
    change U.T*U.stages*((J:ℝ)*(15/(8*H.radius j))*(displacement U.p U.stages (live S) erased+H.radius (j+1)))≤U.budget
    rw [Λ,curr,←mul_assoc]
    cases dropBatch with
    | false =>
      have lower : 0≤(S.replacement:ℝ) := by exact_mod_cast paid.rate_pos.le
      have rate : (live S).rate=(S.replacement:ℝ) := by simp [live,min_eq_right (paid.rate_half.trans (by norm_num : (1:ℝ)/2≤1)),max_eq_right lower]
      simpa only [erased,Bool.false_eq_true,if_false,Lax641446.HistoryProjection.displacement,allocation,rate,Parameters.displacement] using paid.previous_cost
    | true =>
      have pos : 0≤(S.scale:ℝ) := by exact_mod_cast paid.scale_pos.le
      simpa only [erased,if_true,Lax641446.HistoryProjection.displacement,subbatch,Finset.card_map,Finset.card_univ,Fintype.card_fin,live,abs_of_nonneg pos] using paid.deletion_cost
  · intro h mh ν low
    rw [Lax641446Proofs.WeightedComparison.raw] at low
    have y := (mul_le_mul_of_nonneg_left (lo h mh) W.coe_nonneg).trans low
    rw [le_div_iff₀ (by exact_mod_cast U.stages_pos)]
    apply (mul_le_mul_iff_right₀ U.T_pos).mp
    let v := ∫ z, defect H.history pre (live S) (later.map live) eq erased (H.radius j) (H.radius (j+1)) h z ∂law H P
    change U.T*U.stages*v≤U.T*ν at y
    change U.T*(v*U.stages)≤U.T*ν
    linarith only [y]

/--
---
conclusion: Lax641446.ProjectionBudget.stage
---
At the chosen prefix the two radii are the preceding radius and the
newly funded radius. The deleted subbatch has exactly the first tested
slots. Multiply each constructed comparison by its common weight and
apply the appropriate witness bound. Division by the positive weight
gives the gradient error per stage.
-/
theorem stage (H : Plan U k) (P : Sampler M k) (before : List StageChoice) (S : StageChoice) (later : List StageChoice)
    (split : H.choices.reverse=before++S::later) (dropBatch : Bool) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : limit H before.length (live S)≤R) :
    let pre := before.map live
    let j := before.length
    ∃ (eq : H.history=pre++live S::later.map live) (small : S.batch≤(live S).count) (V : Scheme b a),
      let erased := if dropBatch then some (subbatch S small) else none
      V.bounded R ∧ V.raw (fun _ _ => 1)=U.T*U.stages*((2^(endSize k 0 pre):ℕ)*(15/(8*H.radius j))) ∧
      (∀ w, V.raw (fun X Y => |X w-Y w|)≤U.budget) ∧
      ∀ h : Score b → Bool, Measurable h → ∀ ν : ℝ, V.raw (fun X Y => disagree (h X) (h Y))≤U.T*ν →
        (∫ z, defect H.history pre (live S) (later.map live) eq erased (H.radius j) (H.radius (j+1)) h z ∂law H P)≤ν/U.stages := by
  obtain ⟨eq,small,V,_,rest⟩ := stage_raw H P before S later split dropBatch a R fit room
  exact ⟨eq,small,V,rest⟩

end
end Lax641446Proofs.ProjectionBudget
