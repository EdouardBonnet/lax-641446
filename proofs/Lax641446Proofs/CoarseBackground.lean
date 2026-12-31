import Lax641446.CoarseBackground
import Lax641446Proofs.HistoryProjection
import Lax641446Proofs.DeletedBackgrounds

namespace Lax641446Proofs.CoarseBackground
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.CoarseBackground
noncomputable section
open scoped Classical
variable {b k l : ℕ} {M : Tests b}
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

private instance worldPr (P : Sampler M k) (l : ℕ) (js : List Stage) : IsProbabilityMeasure (worldLaw P l js) :=
  Lax641446.ScoreHistory.probability P l js
private instance samplePr (P : Sampler M k) (l : ℕ) (s : Stage) : IsProbabilityMeasure (sampleLaw P (2^l) s.rate s.lower s.upper) :=
  (Lax641446.PresentedTrials.distribution P _ _ _ _).1
private instance batchPr (P : Sampler M k) (l : ℕ) (s : Stage) : IsProbabilityMeasure (batchLaw P l s) := by unfold batchLaw; infer_instance

/--
---
conclusion: Lax641446.CoarseBackground.independent
---
Split the active world at the specified prefix. Its remaining first batch
has independent slot coordinates and is independent of its suffix.
Move this batch past the independent smoothing noise and group the other
variables as the outside sample.
-/
theorem independent (P : Sampler M k) (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) :
    MeasurePreserving (separate (M:=M) (k:=k) l pre s post)
      ((worldLaw P l (pre++s::post)).prod (noiseLaw k l (pre++s::post) ξ))
      ((outsideLaw P l pre s post ξ).prod (batchLaw P (endSize k l pre) s)) := by
  let α := worldLaw P l pre
  let β := batchLaw P (endSize k l pre) s
  let γ := worldLaw P (nextSize k (endSize k l pre) s) post
  let η := noiseLaw k l (pre++s::post) ξ
  have pa : IsProbabilityMeasure α := worldPr ..
  have pb : IsProbabilityMeasure β := batchPr ..
  have pc : IsProbabilityMeasure γ := worldPr ..
  have pn : IsProbabilityMeasure η := (Lax641446.HistoryNoise.support (M:=M) k l _ ξ pos).1
  have cut := Lax641446.HistorySplit.independent P l pre (s::post)
  have out := (measurePreserving_prodAssoc α γ β).symm.comp ((MeasurePreserving.id α).prod (Measure.measurePreserving_swap (μ:=β) (ν:=γ)))
  have rotate := (measurePreserving_prodAssoc (α.prod γ) η β).symm.comp
    (((MeasurePreserving.id (α.prod γ)).prod (Measure.measurePreserving_swap (μ:=β) (ν:=η))).comp (measurePreserving_prodAssoc (α.prod γ) β η))
  exact rotate.comp ((out.comp cut).prod (MeasurePreserving.id η))

theorem prefix_shift (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (x : World M k l (pre++s::post)) (z : Noise k l (pre++s::post)) :
    shift old (pre++s::post) pre.length x z=shift old pre pre.length (Lax641446.HistorySplit.split l pre (s::post) x).1 (prefixNoise k l pre s post z) := by
  induction pre generalizing l with
  | nil => rfl
  | cons q pre ih =>
    funext w
    exact congrArg (z.1 (cell old w)+·) (congrFun (ih (nextNames old x.1) x.2 z.2) w)

/--
---
conclusion: Lax641446.CoarseBackground.lookup
---
Stop the processed score after the current batch. Earlier stages
contribute their actual scores, and later stages contribute their
primary scores. The coarse noise reads only the prefix. The remaining
summands are the current slots evaluated on the last prefix partition.
-/
theorem lookup (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (B : Score b)
    (z : World M k l (pre++s::post) × Noise k l (pre++s::post)) :
    let h := separate l pre s post z
    B+after old (pre++s::post) (pre.length+1) z.1+shift old (pre++s::post) pre.length z.1 z.2=
      background old pre s post B h.1+∑ i, contribution old pre s post h.1 (h.2 i) := by
  let t := Lax641446.HistorySplit.split l pre (s::post) z.1
  let o := ending old pre t.1
  have zero : after (nextNames o t.2.1) post 0 t.2.2=start _ post t.2.2 := by cases post <;> rfl
  have step : after o (s::post) 1 t.2=actual o s t.2.1+start _ post t.2.2 := congrArg (actual o s t.2.1+·) zero
  rw [Lax641446.HistorySplit.score old pre (s::post) 1 z.1,prefix_shift,show after (ending old pre t.1) (s::post) 1 t.2=_ from step]
  funext w
  simp only [Pi.add_apply,Finset.sum_apply,background,separate,contribution,actual,Finset.mul_sum,t,o]
  abel

theorem complete_m (P : Sampler M k) (old : Names b l) (js : List Stage) : Measurable (after (M:=M) (k:=k) old js js.length) := by
  induction js generalizing l with
  | nil => exact measurable_const
  | cons s js ih =>
    let tail := fun (o : Names b (nextSize k l s)) => after (M:=M) (k:=k) o js js.length
    have mt : Measurable (Function.uncurry tail) := measurable_from_prod_countable_right (fun o => ih o)
    have ma : Measurable (actual (M:=M) (k:=k) old s) := by
      apply measurable_pi_lambda
      intro w
      exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
        (measurable_pi_apply w).comp ((Lax641446Proofs.HistoryProjection.trial_m P s old).comp (measurable_pi_apply i)))
    exact (ma.comp measurable_fst).add (mt.comp (((Lax641446Proofs.ScoreHistory.names_m old s).comp measurable_fst).prodMk measurable_snd))

private theorem noise_m (k l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) : Measurable (prefixNoise k l pre s post) := by
  induction pre generalizing l with
  | nil => exact measurable_fst
  | cons q pre ih => exact measurable_fst.prodMk ((ih _).comp measurable_snd)

theorem background_m (P : Sampler M k) (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (B : Score b) :
    Measurable (background (M:=M) (k:=k) old pre s post B) := by
  have z₁ : Measurable (fun z : Outside M k l pre s post => z.1.1) := measurable_fst.comp measurable_fst
  have z₂ : Measurable (fun z : Outside M k l pre s post => z.1.2) := measurable_snd.comp measurable_fst
  have ms : Measurable (fun z : Outside M k l pre s post => shift old pre pre.length z.1.1 (prefixNoise k l pre s post z.2)) :=
    measurable_pi_lambda _ fun w => (Lax641446.HistoryNoise.measurable old pre pre.length w).comp
      (z₁.prodMk ((noise_m k l pre s post).comp measurable_snd))
  exact (((measurable_const (a:=B)).add ((complete_m P old pre).comp z₁)).add
    ((Lax641446.ScoreHistory.demand_marginal P _ post).measurable.comp z₂)).add ms

theorem contribution_m (P : Sampler M k) (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) :
    Measurable (Function.uncurry (contribution (M:=M) (k:=k) old pre s post)) := by
  have score : Measurable (fun z : Names b (endSize k l pre) × One M k l pre => trialScore z.1 z.2) :=
    measurable_from_prod_countable_right (fun o => Lax641446Proofs.HistoryProjection.trial_m P s o)
  have o : Measurable (fun z : Outside M k l pre s post × One M k l pre => ending old pre z.1.1.1) :=
    (Lax641446Proofs.CumulativeComparison.end_m (M:=M) (k:=k) old pre).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  apply measurable_pi_lambda
  intro w
  exact measurable_const.mul ((measurable_pi_apply w).comp (score.comp (o.prodMk measurable_snd)))

private theorem renumber {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ] {n m : ℕ} (eq : n=m) :
    MeasurePreserving (fun y : Fin m → Y => fun i : Fin n => y (i.cast eq)) (Measure.pi fun _ => ρ) (Measure.pi fun _ => ρ) := by
  subst m; exact MeasurePreserving.id _

theorem kernel_probability (P : Sampler M k) (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (B : Score b) (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) (n : ℕ) : IsProbabilityMeasure (kernel P old pre s post B ξ n) := by
  have ps : IsProbabilityMeasure (slotLaw P l pre s) := samplePr ..
  have pn := (Lax641446.HistoryNoise.support (M:=M) k l (pre++s::post) ξ pos).1
  have pμ : IsProbabilityMeasure (outsideLaw P l pre s post ξ) := by unfold outsideLaw; infer_instance
  have py : IsProbabilityMeasure (Lax641446.DeletedBackgrounds.draws n (slotLaw P l pre s)) := by unfold Lax641446.DeletedBackgrounds.draws; infer_instance
  exact Measure.isProbabilityMeasure_map (Lax641446Proofs.DeletedBackgrounds.score_m (n:=n) _ _ (background_m P old pre s post B) (contribution_m P old pre s post)).aemeasurable

/--
---
conclusion: Lax641446.CoarseBackground.marginal
---
In the separated experiment the batch is an independent product. Split
off the chosen draw and send the others, with the outside sample, to
their summed score. Their law uses only the number of remaining slots,
so every deletion gives the same score law, independent of the entire
deleted draw.
-/
theorem marginal (P : Sampler M k) (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (B : Score b) (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) (n : ℕ) (cnt : n+1=s.count) (i : Fin (n+1)) :
    MeasurePreserving (deleted old pre s post B cnt i) ((worldLaw P l (pre++s::post)).prod (noiseLaw k l (pre++s::post) ξ))
      ((kernel P old pre s post B ξ n).prod (slotLaw P l pre s)) := by
  let μ := outsideLaw P l pre s post ξ
  let ρ := slotLaw P l pre s
  let η := Lax641446.DeletedBackgrounds.draws n ρ
  have ps : IsProbabilityMeasure ρ := samplePr ..
  have pn := (Lax641446.HistoryNoise.support (M:=M) k l (pre++s::post) ξ pos).1
  have pμ : IsProbabilityMeasure μ := by unfold μ outsideLaw; infer_instance
  have py : IsProbabilityMeasure η := by unfold η Lax641446.DeletedBackgrounds.draws; infer_instance
  let α := background (M:=M) (k:=k) old pre s post B
  let V := contribution (M:=M) (k:=k) old pre s post
  let score := fun z : Outside M k l pre s post × (Fin n → One M k l pre) => α z.1+∑ j, V z.1 (z.2 j)
  have m : Measurable score := Lax641446Proofs.DeletedBackgrounds.score_m (n:=n) α V (background_m P old pre s post B) (contribution_m P old pre s post)
  have base := Lax641446.CoarseBackground.independent P l pre s post ξ pos
  have stage := ((MeasurePreserving.id μ).prod (renumber ρ cnt)).comp base
  have split := Lax641446.DeletedBackgrounds.independent n μ ρ α V (fun _ => ())
    (background_m P old pre s post B) (contribution_m P old pre s post) measurable_const i
  have pk : IsFiniteMeasure (Lax641446.DeletedBackgrounds.kernel n μ ρ α V (fun _ => ())) := by
    unfold Lax641446.DeletedBackgrounds.kernel Lax641446.DeletedBackgrounds.draws
    infer_instance
  have forget : MeasurePreserving Prod.fst
      (Lax641446.DeletedBackgrounds.kernel n μ ρ α V (fun _ => ()))
      (kernel P old pre s post B ξ n) := by
    refine ⟨measurable_fst, ?_⟩
    exact Measure.map_map measurable_fst (m.prodMk measurable_const)
  exact (forget.prod (MeasurePreserving.id ρ)).comp (split.comp stage)

end
end Lax641446Proofs.CoarseBackground
