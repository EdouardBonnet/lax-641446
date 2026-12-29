import Lax641446.HistoryPrices
import Lax641446Proofs.ScoreIntegrals
import Lax641446.ForcedHistory
import Lax641446Proofs.AdjacentNoise
import Lax641446Proofs.HistoryMarks

namespace Lax641446Proofs.ForcedHistory
open MeasureTheory Lax641446.ScoreHistory Lax641446.FundedHistory Lax641446.ScoreFunding Lax641446.ScoreKeys
open Lax641446.PresentedTrials Lax641446.PresentedForcing Lax641446.ExteriorSelection Lax641446.ScorePathMenu
open Lax641446.RoundedScores Lax641446.AdjacentNoise Lax641446.HistoryMarks Lax641446.PrimaryScoreLaw
open Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.ForcedHistory
open scoped Classical NNReal
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}

private theorem changed_m (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count) :
    Measurable (fun z : Trial M k (2^(endSize k l pre)) × World M k l (pre++s::post) => changeTrial l pre s post i z.1 z.2) := by
  induction pre generalizing l with
  | nil =>
    let V := Trial M k (2^l) × World M k l (s::post)
    have head : Measurable (fun z : V => Function.update z.2.1 i ((z.2.1 i).1,z.1)) := by
      apply measurable_pi_lambda
      intro j
      by_cases eq : j=i
      · subst j
        simp only [Function.update_self]
        exact (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk measurable_fst
      · simp only [Function.update_of_ne eq]
        exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    exact head.prodMk (measurable_snd.comp measurable_snd)
  | cons q qs ih =>
    exact (measurable_fst.comp measurable_snd).prodMk ((ih (nextSize k l q)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

private theorem force_m (req : Request M) (J : ℕ) :
    Measurable (fun z : (Fin J → Bool) × Fresh b k => force req z.1 z.2) := by
  cases req with
  | none => exact measurable_const.prodMk measurable_snd
  | some p =>
    obtain ⟨m,side⟩ := p
    exact ((measurable_of_finite (fun d : Fin J → Bool => some (m,d,true))).comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk measurable_const))

private theorem rebuilt_m {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    {N : ℕ} (slot : Fin N → Fin s.count) (req : Request M) : Measurable (rebuild (k:=k) pre s post eq slot req) := by
  subst js
  let l := endSize k 0 pre
  let X := World M k 0 (pre++s::post)
  let upd (i : Fin N) (p : Trial M k (2^l) × X) := changeTrial 0 pre s post (slot i) p.1 p.2
  have core : Measurable (Function.uncurry upd) := measurable_from_prod_countable_right (fun i => changed_m 0 pre s post (slot i))
  exact (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    (core.comp ((measurable_snd.comp measurable_fst).prodMk (((force_m req (2^l)).comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst)))))

private theorem changed_value {l : ℕ} (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (d : Trial M k (2^(endSize k l pre))) (x : World M k l (pre++s::post)) (w : Assignment b) :
    let list := pre++s::post
    let o := previous old pre s post x
    let z := pick l pre s post x i
    after old list (pre.length+1) (changeTrial l pre s post i d x) w-after old list (pre.length+1) x w =
      s.scale*(trialScore o (z.1,d) w-trialScore o z w) := by
  induction pre generalizing l with
  | nil =>
    have initial (o : Names b (nextSize k l s)) (y : World M k (nextSize k l s) post) : after o post 0 y=start (nextSize k l s) post y := by cases post <;> rfl
    dsimp only [List.nil_append,List.length_nil,changeTrial,after,Pi.add_apply,previous,pick]
    rw [initial,initial,add_sub_add_right_eq_sub]
    simp only [actual,←mul_sub,←Finset.sum_sub_distrib]
    apply congrArg (s.scale * ·)
    rw [Finset.sum_eq_single i]
    · rw [Function.update_self]; rfl
    · intro j _ ne; rw [Function.update_of_ne ne,sub_self]
    · simp
  | cons q qs ih =>
    change (actual old q x.1 w + _)-(actual old q x.1 w + _) = _
    rw [add_sub_add_left_eq_sub]
    exact ih (nextNames old x.1) d x.2

private theorem unit_endpoint (req : Request M) {l : ℕ} (o : Names b l)
    (p : Lax641446.ScoreCells.Program b k × ℝ) (d : Fin (2^l) → Bool) (y : Fresh b k) (w : Assignment b)
    (primary : |p.2*indicator (p.1.eval w)|≤1) (amp : |y.2.1|≤1) :
    |trialScore o (p,force req d y) w|≤1 := by
  cases req with
  | none => exact primary
  | some c =>
    obtain ⟨m,side⟩ := c
    cases m with
    | inl v =>
      cases side <;> cases dd : d (Lax641446.ScoreCells.cell o w) <;> cases hit : y.1.1.eval w <;>
        norm_num [trialScore,Lax641446.PresentedTrials.decode,force,Lax641446.ScorePathMenu.update,sign,path,endpoints,Lax641446.PrimitivePrograms.pairEval,dd,hit,indicator]
    | inr m =>
      rcases m with ⟨j,bit⟩ | bit
      · cases bit <;> cases side <;> cases dd : d (Lax641446.ScoreCells.cell o w) <;> cases h₁ : y.1.1.eval w <;> cases h₂ : y.1.2.eval w <;>
          norm_num [trialScore,Lax641446.PresentedTrials.decode,force,Lax641446.ScorePathMenu.update,sign,path,endpoints,Lax641446.PrimitivePrograms.pairEval,dd,h₁,h₂,indicator]
      · cases bit <;> cases side <;> cases dd : d (Lax641446.ScoreCells.cell o w) <;> cases h₁ : y.1.1.eval w <;>
          simp [trialScore,Lax641446.PresentedTrials.decode,force,Lax641446.ScorePathMenu.update,sign,path,endpoints,Lax641446.PrimitivePrograms.pairEval,dd,h₁,indicator,amp]

private theorem batch_bounds (P : Sampler M k) (l : ℕ) (s : Stage) : ∀ᵐ x ∂batchLaw P l s, ∀ i (o : Names b l) w,
    |(x i).1.2*indicator ((x i).1.1.eval w)|≤1 ∧ |trialScore o (x i) w|≤1 := by
  have source := Lax641446Proofs.PresentedTrials.distribution P (2^l) s.rate s.lower s.upper
  have prob := source.1
  have good := source.2.quasiMeasurePreserving.ae (Lax641446Proofs.ScoreReplacementCost.state_bound M (Lax641446.WidthThreshold.vertical M none) s.rate s.lower s.upper)
  apply ae_all_iff.mpr
  intro i
  exact ((measurePreserving_eval (fun _ : Fin s.count => sampleLaw P (2^l) s.rate s.lower s.upper) i).quasiMeasurePreserving.ae good).mono
    (fun x hx o w => hx w (Lax641446.ScoreCells.cell o))

private theorem numeric {js : List Stage} (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M) :
    ∀ᵐ z ∂Lax641446.ForcedHistory.trialLaw P js req N (2^(endSize k 0 pre)) pos, ∀ w,
      |Lax641446.FrozenScoreExperiment.score Fin.elim0 js (pre.length+1) (rebuild pre s post eq slot req z) w|≤bound js s := by
  subst js
  let js := pre++s::post
  let l := endSize k 0 pre
  let J := 2^l
  let μ := Lax641446.FrozenScoreExperiment.law P 0 js
  let I := (pmf (Lax641446.FourCalibration.uniform (Fin N) ⟨⟨0,pos⟩⟩)).toMeasure
  let D := (pmf (Lax641446.FourCalibration.uniform (Fin J → Bool) inferInstance)).toMeasure
  let F := freshLaw P (mode req)
  let Γ := (μ.prod I).prod (D.prod F)
  have m := Lax641446Proofs.FrozenScoreExperiment.bounds P 0 js
  have pμ : IsProbabilityMeasure μ := m.1
  have pF : IsProbabilityMeasure F := by unfold F freshLaw; infer_instance
  have p0 := Lax641446Proofs.ScoreHistory.probability P 0 js
  have proj : MeasurePreserving (fun z : Draw M k N J js => z.1.1) Γ μ := measurePreserving_fst.comp measurePreserving_fst
  have draw : MeasurePreserving (fun z : Draw M k N J js => z.2.2) Γ F := measurePreserving_snd.comp measurePreserving_snd
  have batch : MeasurePreserving (fun z : Draw M k N J js => pick 0 pre s post z.1.1.2) Γ (batchLaw P l s) :=
    ((Lax641446Proofs.HistoryMarks.batch_marginal P 0 pre s post).comp measurePreserving_snd).comp proj
  have fresh : ∀ᵐ y ∂F, |y.2.1|≤1 := (Measure.quasiMeasurePreserving_snd (μ:=(pmf (P.fresh (mode req))).toMeasure) (ν:=amplitude.prod time)).ae
    ((Measure.quasiMeasurePreserving_fst (μ:=amplitude) (ν:=time)).ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support)
  filter_upwards [proj.quasiMeasurePreserving.ae m.2,batch.quasiMeasurePreserving.ae (batch_bounds P l s),draw.quasiMeasurePreserving.ae fresh] with z hz hbatch hy w
  let i := slot z.1.2
  let x := z.1.1.2
  let o := previous Fin.elim0 pre s post x
  let cell := pick 0 pre s post x i
  let trial := force req z.2.1 z.2.2
  have hc := hbatch i o w
  have hu := unit_endpoint req o cell.1 z.2.1 z.2.2 w hc.1 hy
  let before := Lax641446.FrozenScoreExperiment.score Fin.elim0 js (pre.length+1) z.1.1 w
  let updated := Lax641446.FrozenScoreExperiment.score Fin.elim0 js (pre.length+1) (rebuild pre s post rfl slot req z) w
  have diff : updated-before = s.scale*(trialScore o (cell.1,trial) w-trialScore o cell w) := by
    simp only [updated,before,Lax641446.FrozenScoreExperiment.score,Pi.add_apply,Lax641446.ForcedHistory.rebuild,add_sub_add_left_eq_sub]
    exact changed_value Fin.elim0 pre s post i trial x w
  have gap : |updated-before|≤2*|s.scale| := by
    rw [diff,abs_mul,mul_comm 2]
    have one : |trialScore o cell w|≤1 := hc.2
    have two : |trialScore o (cell.1,trial) w|≤1 := hu
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans ((add_le_add two one).trans_eq (by norm_num))) (abs_nonneg _)
  change |updated| ≤ bound js s
  exact (by simpa only [sub_zero] using abs_sub_le updated before 0 : |updated|≤|updated-before|+|before|).trans
    ((add_le_add gap (hz Fin.elim0 (pre.length+1) w)).trans_eq (add_comm ..))

/--
---
conclusion: Lax641446.ForcedHistory.distribution
---
Insert the new trial while retaining its primary pair and the rest of
the sampled history. At the processed stage only one summand changes.
The absolute values of its original and forced values are at most one,
so its addition to the uniform score radius is at most twice the scale.
-/
theorem distribution (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M) :
    let Q := Lax641446.ForcedHistory.law H P pre s post eq pos slot req
    MeasurePreserving (rebuild pre s post eq slot req) (Lax641446.ForcedHistory.trialLaw P H.history req N (2^(endSize k 0 pre)) pos) Q ∧
    IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, ∀ w, |Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history (pre.length+1) x w|≤bound H.history s := by
  let Q := Lax641446.ForcedHistory.law H P pre s post eq pos slot req
  have m := rebuilt_m (k:=k) pre s post eq slot req
  have mp : MeasurePreserving _ _ Q := m.measurePreserving _
  have ws := (Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history).1
  have fr : IsProbabilityMeasure (freshLaw P (mode req)) := by unfold freshLaw; infer_instance
  have pr : IsProbabilityMeasure (Lax641446.ForcedHistory.trialLaw P H.history req N (2^(endSize k 0 pre)) pos) := by unfold Lax641446.ForcedHistory.trialLaw; infer_instance
  refine ⟨mp,Measure.isProbabilityMeasure_map m.aemeasurable,?_⟩
  have measurable : Measurable (Lax641446.FrozenScoreExperiment.score (M:=M) (k:=k) Fin.elim0 H.history (pre.length+1)) := by
    have means := (Lax641446Proofs.FundedHistory.stages H).2.2.1
    have mu := (Lax641446Proofs.ScoreHistory.demand_marginal P 0 H.history).measurable
    apply measurable_pi_lambda
    intro w
    have st := (measurable_pi_apply w).comp mu
    have md := (Lax641446Proofs.ScoreHistory.cumulative P U.p U.stages U.p_pos U.stages_pos Fin.elim0 H.history (fun t mem => (means t mem).1) (pre.length+1) w).1
    have cur : Measurable (fun x : World M k 0 H.history => after Fin.elim0 H.history (pre.length+1) x w) := by
      simpa only [Pi.add_def,Function.comp_apply,sub_add_cancel] using md.add st
    exact (st.comp measurable_fst).add (cur.comp measurable_snd)
  have ms : MeasurableSet {x : History M k H.history | ∀ w, |Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history (pre.length+1) x w|≤bound H.history s} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w => measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply w).comp measurable)) measurable_const
  exact (ae_map_iff m.aemeasurable ms).2 (numeric P pre s post eq pos slot req)

theorem comparison_raw (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : ∀ t∈[pre.length,pre.length+1], bound H.history s+Lax641446.HistoryNoise.budget H.history H.radius t≤R) (c : ℝ≥0) :
    let j := pre.length
    let Q := Lax641446.ForcedHistory.law H P pre s post eq pos slot req
    ∃ S : Scheme b a, Lax641446.HistoryPrices.Accounts S
      (fun g => c * Lax641446.HistoryPrices.adjacent H j Q g) ∧
      S.bounded R ∧ S.raw (fun _ _ => 1)=c ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)≤c*H.radius (j+1)) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*(∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ S.raw (fun X Y => disagree (h X) (h Y)) := by
  obtain ⟨_,pr,sup⟩ := distribution H P pre s post eq pos slot req
  have len := (Lax641446Proofs.FundedHistory.stages H).1
  rw [eq,List.length_append,List.length_cons] at len
  obtain ⟨V,bd,mass,rep,truth,low⟩ := Lax641446Proofs.AdjacentNoise.realized H P pre.length (by omega) _ c a R fit _ sup room
  refine ⟨V,?_,bd,mass,truth,low⟩
  intro g mg
  apply rep g mg.1
  have positive := fun i => ((FundedHistory.stages H).2.2.2 i).1
  have := (HistoryNoise.support (M:=M) k 0 H.history H.radius positive).1
  exact ScoreIntegrals.integrable _ mg (AdjacentNoise.score_m H P _ _) (AdjacentNoise.score_m H P _ _)

/--
---
conclusion: Lax641446.ForcedHistory.comparison
---
Use the realized probability measure on rebuilt histories for both
successive smoothing levels. Their total mass is the assigned weight
and their witness difference costs at most that weight times the
new radius. The same law bounds the smoothed lookup discrepancy.
-/
theorem comparison (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M)
    (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : ∀ t∈[pre.length,pre.length+1], bound H.history s+Lax641446.HistoryNoise.budget H.history H.radius t≤R) (c : ℝ≥0) :
    let j := pre.length
    let Q := Lax641446.ForcedHistory.law H P pre s post eq pos slot req
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)=c ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)≤c*H.radius (j+1)) ∧
      ∀ h : Score b → Bool, Measurable h →
        c*(∫ x, |average H j j h x-average H j (j+1) h x| ∂Q) ≤ S.raw (fun X Y => disagree (h X) (h Y)) := by
  obtain ⟨V,_,rest⟩ := comparison_raw H P pre s post eq pos slot req a R fit room c
  exact ⟨V,rest⟩

end
end Lax641446Proofs.ForcedHistory
