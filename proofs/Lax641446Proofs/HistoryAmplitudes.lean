import Lax641446.HistoryAmplitudes
import Lax641446Proofs.HistoryNoise
import Lax641446Proofs.MarkedTrials

namespace Lax641446Proofs.HistoryAmplitudes
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.ScoreHistory Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.PresentedForcing
open Lax641446.ScorePathMenu Lax641446.FiniteWeights Lax641446.PrimaryScoreLaw Lax641446.HistoryAmplitudes
open scoped Classical
noncomputable section
variable {b k l : ℕ} {M : Tests b} {j : Stage} {js : List Stage}
local instance namesSpace (b k : ℕ) : MeasurableSpace (Names b k) := ⊤
local instance namesDiscrete (b k : ℕ) : DiscreteMeasurableSpace (Names b k) := ⟨fun _ => trivial⟩

private theorem names (E : Context M k l j js) (a c : ℝ) (z : Trial M k (2^l)) :
    nextNames E.old (insertTrial j E.batch E.slot E.program a z) = nextNames E.old (insertTrial j E.batch E.slot E.program c z) := by
  apply congrArg (refine E.old)
  funext t
  by_cases h : t=E.slot
  · subst t; simp [insertTrial,questions]
  · simp [insertTrial,h]

/--
---
conclusion: Lax641446.HistoryAmplitudes.replaced
---
Changing the distinguished amplitude leaves the query lists unchanged.
With a replacement tag its own contribution uses the fresh path data.
Every later score and every noise entry is then read with the same
partition and the same later samples.
-/
theorem replaced (E : Context M k l j js) (a c : ℝ) (tag : Tag M (2^l)) (z : Fresh b k) :
    E.score a (some tag,z) = E.score c (some tag,z) := by
  let x (v : ℝ) := insertTrial j E.batch E.slot E.program v (some tag,z)
  have n : nextNames E.old (x a) = nextNames E.old (x c) := names E a c _
  have aeq : actual E.old j (x a) = actual E.old j (x c) := by
    funext w
    apply congrArg (j.scale * ·)
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t=E.slot
    · subst t; simp [x,insertTrial,trialScore,decode,Lax641446.ScorePathMenu.update]
    · simp [x,insertTrial,h]
  have sh : shift E.old (j::js) E.level (x a,E.later) E.noise = shift E.old (j::js) E.level (x c,E.later) E.noise := by
    cases E.level with
    | zero => rfl
    | succ t => simp only [shift,n]
  change E.background+(actual E.old j (x a)+after (nextNames E.old (x a)) js E.processed E.later)+_ =
    E.background+(actual E.old j (x c)+after (nextNames E.old (x c)) js E.processed E.later)+_
  rw [aeq,n,sh]

private theorem scores_m (E : Context M k l j js) (P : Sampler M k) : Measurable (Function.uncurry E.score) := by
  let batch (z : ℝ × Trial M k (2^l)) := insertTrial j E.batch E.slot E.program z.1 z.2
  have mb : Measurable batch := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i=E.slot
    · subst i; simp only [batch,insertTrial,Function.update_self]
      exact (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    · simp only [batch,insertTrial,Function.update_of_ne h]; exact measurable_const
  have mn := (Lax641446Proofs.ScoreHistory.names_m E.old j).comp mb
  have md := (Lax641446.PresentedTrials.distribution P (2^l) j.rate j.lower j.upper).2.measurable
  apply measurable_pi_lambda
  intro w
  have mt (i : Fin j.count) : Measurable (fun z => trialScore E.old (batch z i) w) := by
    let d := fun z => decode (batch z i)
    have m : Measurable d := md.comp ((measurable_pi_apply i).comp mb)
    have old : Measurable (fun z => (d z).1.2*indicator ((d z).1.1 w)) :=
      (measurable_snd.comp (measurable_fst.comp m)).mul ((measurable_of_finite indicator).comp ((measurable_pi_apply w).comp (measurable_fst.comp (measurable_fst.comp m))))
    have dist := (Lax641446Proofs.ScoreReplacementCost.difference_m M (cell E.old) w).comp m
    have eq z : trialScore E.old (batch z i) w = Lax641446.ScoreReplacementCost.difference M (cell E.old) w (d z)+(d z).1.2*indicator ((d z).1.1 w) := by
      simp only [Lax641446.ScoreReplacementCost.difference,sub_add_cancel]; rfl
    exact (funext eq) ▸ dist.add old
  have ma : Measurable (fun z => actual E.old j (batch z) w) := measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => mt i)
  have later := (measurable_of_finite (fun o : Names b (nextSize k l j) => after o js E.processed E.later w)).comp mn
  have world : Measurable (fun z : ℝ × Trial M k (2^l) => ((batch z,E.later) : World M k l (j::js))) :=
    mb.prodMk measurable_const
  have noise : Measurable (fun z : ℝ × Trial M k (2^l) => shift E.old (j::js) E.level (batch z,E.later) E.noise w) := (Lax641446.HistoryNoise.measurable E.old (j::js) E.level w).comp (world.prodMk measurable_const)
  exact (measurable_const.add (ma.add later)).add noise

private theorem tag_center (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    (f : ℝ → Trial M k J → Bool) (mf : Measurable (Function.uncurry f))
    (same : ∀ u v (t : Tag M J) y, f u (some t,y)=f v (some t,y)) (a : ℝ) :
    let ordinary u := ∫ z, indicator (f u z) ∂trialLaw P J α h0 h1
    let shared u := ∫ z, indicator (f u (none,z)) ∂freshLaw P (chosen (J:=J) none)
    ordinary a-(∫ c, ordinary c ∂amplitude) = (1-α)*(shared a-∫ c, shared c ∂amplitude) := by
  let V (u : ℝ) (z : Trial M k J) := indicator (f u z)
  let Q := trialLaw P J α h0 h1
  let R := freshLaw P (chosen (J:=J) none)
  have : IsProbabilityMeasure Q := Lax641446Proofs.PresentedForcing.trialPr P J α h0 h1
  have : IsProbabilityMeasure R := by unfold R freshLaw; infer_instance
  have m : Measurable (Function.uncurry V) := (measurable_of_finite indicator).comp mf
  have bd u z : |V u z|≤1 := by cases h : f u z <;> simp [V,h,indicator]
  have mc (u : ℝ) : Measurable (V u) := m.comp (measurable_const.prodMk measurable_id)
  have ms (u : ℝ) : Measurable (fun z => V u (none,z)) := (mc u).comp (measurable_const.prodMk measurable_id)
  have io u : Integrable (V u) Q := .of_bound (mc u).aestronglyMeasurable 1 (.of_forall (bd u))
  have is u : Integrable (fun z => V u (none,z)) R := .of_bound (ms u).aestronglyMeasurable 1 (.of_forall fun z => bd u (none,z))
  let ordinary (u : ℝ) := ∫ z, V u z ∂Q
  let shared (u : ℝ) := ∫ z, V u (none,z) ∂R
  have step (c : ℝ) : ordinary a-ordinary c = (1-α)*(shared a-shared c) := by
    change (∫ z, V a z ∂Q)-(∫ z, V c z ∂Q) = (1-α)*((∫ z, V a (none,z) ∂R)-∫ z, V c (none,z) ∂R)
    rw [←integral_sub (io a) (io c),←integral_sub (is a) (is c)]
    have br (z : Fresh b k) : |V a (none,z)-V c (none,z)|≤1 := by
      cases ha : f a (none,z) <;> cases hc : f c (none,z) <;> norm_num [V,ha,hc,indicator]
    have identity (z : Trial M k J) : V a z-V c z = if z.1=none then V a (none,z.2)-V c (none,z.2) else 0 := by
      obtain ⟨tag,z⟩ := z
      cases tag with
      | none => simp
      | some tag => simp [V,same a c tag z]
    exact (integral_congr_ae (.of_forall identity)).trans (Lax641446Proofs.MarkedTrials.atTag P J α h0 h1 none _
      ((ms a).sub (ms c)) br)
  have mo : Measurable (ordinary) := m.stronglyMeasurable.integral_prod_right' (ν:=Q) |>.measurable
  have mix : Measurable (fun z : ℝ × Fresh b k => V z.1 (none,z.2)) := m.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have msh : Measurable (shared) := mix.stronglyMeasurable.integral_prod_right' (ν:=R) |>.measurable
  have jo : Integrable (ordinary) amplitude := .of_bound mo.aestronglyMeasurable 1 (.of_forall fun u => by
    simpa only [probReal_univ,mul_one,one_mul] using norm_integral_le_of_norm_le_const (μ:=Q) (f:=V u) (.of_forall (bd u)))
  have jsh : Integrable (shared) amplitude := .of_bound msh.aestronglyMeasurable 1 (.of_forall fun u => by
    simpa only [probReal_univ,mul_one,one_mul] using norm_integral_le_of_norm_le_const (μ:=R) (f:=fun z => V u (none,z)) (.of_forall fun z => bd u (none,z)))
  have e := integral_congr_ae (μ:=amplitude) (Filter.Eventually.of_forall step)
  rw [integral_const_mul,integral_sub (integrable_const _) jo,integral_sub (integrable_const _) jsh] at e
  simpa using e


/--
---
conclusion: Lax641446.HistoryAmplitudes.centered
---
Subtract the lookup at a second amplitude. Every replaced branch cancels
pointwise, leaving the shared tag with its exact weight. Integrating the
second amplitude against its primary law gives the centered identity.
-/
theorem centered (E : Context M k l j js) (P : Sampler M k) (H : Score b → Bool) (mH : Measurable H) (a : ℝ) :
    E.ordinary P H a - (∫ c, E.ordinary P H c ∂amplitude) =
      (1-j.rate)*(E.shared P H a - ∫ c, E.shared P H c ∂amplitude) := by
  exact tag_center P (2^l) j.rate j.lower j.upper (fun v z => H (E.score v z)) (mH.comp (scores_m E P))
    (fun u v t y => congrArg H (Lax641446.HistoryAmplitudes.replaced E u v t y)) a

end
end Lax641446Proofs.HistoryAmplitudes
