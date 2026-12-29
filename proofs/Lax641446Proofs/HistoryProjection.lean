import Lax641446.HistoryProjection
import Lax641446Proofs.ProjectionComparisons
import Lax641446Proofs.HistorySplit
import Lax641446Proofs.HistoryMarks

namespace Lax641446Proofs.HistoryProjection
open MeasureTheory Set Filter Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores
open Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.HistoryProjection
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters}
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

theorem base_m (H : Plan U k) (P : Sampler M k) (j t : ℕ) : Measurable (base (M:=M) (k:=k) H.history j t) := by
  let js := H.history
  let old : Names b 0 := Fin.elim0
  have pr := (Lax641446Proofs.ScoreHistory.demand_marginal P 0 js).measurable
  have shift : Measurable (prefixShift (M:=M) (k:=k) js j) := by
    cases j with
    | zero => exact measurable_const
    | succ j =>
      apply measurable_pi_lambda
      intro w
      exact (Lax641446Proofs.HistoryNoise.measurable (M:=M) (k:=k) old js j w).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have fit := (Lax641446Proofs.FundedHistory.stages H).2.2.1
  change Measurable ((fun z : WorldPair M k js => Lax641446.FrozenScoreExperiment.score old js t z.1)+prefixShift js j)
  apply Measurable.add _ shift
  apply measurable_pi_lambda
  intro w
  have m := (measurable_pi_apply w).comp pr
  have d := (Lax641446Proofs.ScoreHistory.cumulative P U.p U.stages U.p_pos U.stages_pos old js (fun s hs => (fit s hs).1) t w).1
  have curr : Measurable (fun x : World M k 0 js => after old js t x w) := by
    simpa only [Pi.add_def,Function.comp_apply,sub_add_cancel] using d.add m
  exact (m.comp (measurable_fst.comp measurable_fst)).add (curr.comp (measurable_snd.comp measurable_fst))

private theorem base_rows {a : ℕ} (H : Plan U k) (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (j t : ℕ)
    (z : WorldPair M k H.history) (w v : Assignment b) (same : restrictBits (Lax641446Proofs.CumulativeComparison.names H fit z false) w=restrictBits (Lax641446Proofs.CumulativeComparison.names H fit z false) v) :
    base H.history j t z w=base H.history j t z v ∧ cell (ending Fin.elim0 H.history z.1.2) w=cell (ending Fin.elim0 H.history z.1.2) v := by
  let old : Names b 0 := Fin.elim0
  let js := H.history
  obtain ⟨l,r⟩ := Lax641446Proofs.CumulativeComparison.split_rows fit (ending old js z.1.1) (ending old js z.1.2) same
  have left := congrArg (number _) l
  have right := congrArg (number _) r
  change cell (ending old js z.1.1) w=cell (ending old js z.1.1) v at left
  change cell (ending old js z.1.2) w=cell (ending old js z.1.2) v at right
  have init (ss : List Stage) (x : World M k 0 ss) : after old ss 0 x=start 0 ss x := by cases ss <;> rfl
  have fr : start 0 js z.1.1 w=start 0 js z.1.1 v := by rw [←init,(Lax641446Proofs.ScoreHistory.locality old js 0 z.1.1 w).1,(Lax641446Proofs.ScoreHistory.locality old js 0 z.1.1 v).1,left]
  have ac : after old js t z.1.2 w=after old js t z.1.2 v := by rw [(Lax641446Proofs.ScoreHistory.locality old js t z.1.2 w).1,(Lax641446Proofs.ScoreHistory.locality old js t z.1.2 v).1,right]
  have sh : prefixShift js j z w=prefixShift js j z v := by
    cases j with
    | zero => rfl
    | succ j =>
      simp only [prefixShift,Lax641446Proofs.HistoryNoise.localization]
      exact congrArg (Lax641446.HistoryNoise.table k 0 js j z.2) right
  exact ⟨congrArg₂ (·+·) (congrArg₂ (·+·) fr ac) sh,right⟩

private theorem marginal (P : Sampler M k) (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (r : ℕ → ℝ) (pos : ∀ i, 0<r i) :
    let μ := (Lax641446.FrozenScoreExperiment.law P 0 js).prod (Lax641446.HistoryNoise.noiseLaw k 0 js r)
    let ρ := (worldLaw P 0 pre).map (ending (M:=M) (k:=k) Fin.elim0 pre)
    MeasurePreserving (extract (M:=M) (k:=k) js pre s post eq) μ (ρ.prod (batchLaw P (endSize k 0 pre) s)) := by
  subst js
  let js := pre++s::post
  let μ := worldLaw P 0 js
  let η := Lax641446.HistoryNoise.noiseLaw k 0 js r
  have : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 js r pos).1
  have : IsProbabilityMeasure μ := Lax641446Proofs.ScoreHistory.probability P 0 js
  have := Lax641446Proofs.ScoreHistory.probability P 0 pre
  have := Lax641446Proofs.ScoreHistory.probability P (endSize k 0 pre) (s::post)
  have := Lax641446Proofs.ScoreHistory.probability P (nextSize k (endSize k 0 pre) s) post
  let mp := (Lax641446Proofs.CumulativeComparison.end_m (M:=M) (k:=k) (Fin.elim0 : Names b 0) pre).measurePreserving (worldLaw P 0 pre)
  have pr := (Lax641446Proofs.HistorySplit.independent P 0 pre (s::post)).comp ((measurePreserving_snd (μ:=μ) (ν:=μ)).comp (measurePreserving_fst (μ:=μ.prod μ) (ν:=η)))
  exact (mp.prod measurePreserving_fst).comp pr

private theorem child_rows {l : ℕ} (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (x : World M k l (pre++s::post)) (w v : Assignment b)
    (same : cell (ending old (pre++s::post) x) w=cell (ending old (pre++s::post) x) v) :
    let z := Lax641446.HistorySplit.split l pre (s::post) x
    let o := nextNames (ending old pre z.1) z.2.1
    cell o w=cell o v := by
  induction pre generalizing l with
  | nil =>
    let q := nextNames old x.1
    change cell q w=cell q v
    rw [←Lax641446Proofs.ScoreHistory.ancestor q post x.2 w,←Lax641446Proofs.ScoreHistory.ancestor q post x.2 v]
    exact congrArg (prefixCell k _ post) same
  | cons h pre ih => exact ih (nextNames old x.1) x.2 same

private theorem extracted_rows (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (z : WorldPair M k js) (w v : Assignment b) (same : cell (ending Fin.elim0 js z.1.2) w=cell (ending Fin.elim0 js z.1.2) v) :
    refined js pre s post eq z w=refined js pre s post eq z v := by
  subst js; exact child_rows Fin.elim0 pre s post z.1.2 w v same

theorem trial_m {l : ℕ} (P : Sampler M k) (s : Stage) (old : Names b l) :
    Measurable (fun z : Lax641446.PresentedTrials.Sample M k (2^l) => trialScore old z) := by
  apply measurable_pi_lambda
  intro w
  have md := (Lax641446Proofs.ScoreReplacementCost.difference_m M (cell old) w).comp
    (Lax641446Proofs.PresentedTrials.distribution P (2^l) s.rate s.lower s.upper).2.measurable
  have mi : Measurable (fun z : Lax641446.PresentedTrials.Sample M k (2^l) => z.1.2*indicator (z.1.1.eval w)) :=
    (measurable_snd.comp measurable_fst).mul ((measurable_of_finite (fun v : Lax641446.ScoreCells.Program b k => indicator (v.eval w))).comp (measurable_fst.comp measurable_fst))
  simpa only [Pi.add_def,Function.comp_apply,Lax641446.ScoreReplacementCost.difference,decode,sub_add_cancel,trialScore] using md.add mi

private theorem omitted_m {l : ℕ} (P : Sampler M k) (s : Stage) (d : Finset (Fin s.count)) :
    Measurable (fun z : Names b l × Batch M k l s => selected z.1 s true d z.2) := by
  apply measurable_from_prod_countable_right
  intro old
  apply measurable_pi_lambda
  intro w
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply w).comp ((trial_m P s old).comp (measurable_pi_apply i)))

theorem facts (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count))) {a : ℕ} (fit : endSize k 0 H.history+endSize k 0 H.history≤a) :
    Measurable (coarse (M:=M) (k:=k) H.history pre s post eq erased) ∧ (∀ w, Measurable (fun z : WorldPair M k H.history => refined H.history pre s post eq z w)) ∧
    ∀ z : WorldPair M k H.history, ∀ w v, restrictBits (Lax641446Proofs.CumulativeComparison.names H fit z false) w=restrictBits (Lax641446Proofs.CumulativeComparison.names H fit z false) v →
      coarse H.history pre s post eq erased z w=coarse H.history pre s post eq erased z v ∧ refined H.history pre s post eq z w=refined H.history pre s post eq z v := by
  let l := endSize k 0 pre
  have me := (marginal P H.history pre s post eq H.radius (fun i => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1)).measurable
  refine ⟨?_,?_,?_⟩
  · cases erased with
    | none => exact base_m H P pre.length pre.length
    | some d => exact (base_m H P pre.length (pre.length+1)).sub ((omitted_m P s d).comp me)
  · intro w
    have mn : Measurable (fun z : Names b l × Batch M k l s => nextNames z.1 z.2) := measurable_from_prod_countable_right (fun o => Lax641446Proofs.ScoreHistory.names_m o s)
    exact (measurable_of_finite (fun o : Names b (nextSize k l s) => cell o w)).comp (mn.comp me)
  · intro z w v same
    have r t := base_rows H fit pre.length t z w v same
    have child := extracted_rows H.history pre s post eq z w v (r 0).2
    refine ⟨?_,child⟩
    cases erased with
    | none => exact (r pre.length).1
    | some d =>
      let q := extract H.history pre s post eq z
      have de : selected q.1 s true d q.2 w=selected q.1 s true d q.2 v := by
        change cell (nextNames q.1 q.2) w=cell (nextNames q.1 q.2) v at child
        simp only [selected,if_true,Lax641446Proofs.PresentedTrials.cells]
        exact congrArg (fun u => s.scale*∑ i ∈ d, onCell q.2 i u) child
      exact congrArg₂ (·-·) (r _).1 de

private theorem deleted_bound (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post) :
    ∀ᵐ z ∂law H P, ∀ (d : Finset (Fin s.count)) w, let q := extract H.history pre s post eq z
      |selected q.1 s true d q.2 w|≤d.card*|s.scale| := by
  let l := endSize k 0 pre
  have := Lax641446Proofs.ScoreHistory.probability P 0 pre
  let ρ := (worldLaw P 0 pre).map (ending (M:=M) (k:=k) Fin.elim0 pre)
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (Lax641446Proofs.CumulativeComparison.end_m (M:=M) (k:=k) Fin.elim0 pre).aemeasurable
  have one := (Lax641446Proofs.PresentedTrials.distribution P (2^l) s.rate s.lower s.upper).1
  have : IsProbabilityMeasure (batchLaw P l s) := by unfold batchLaw; infer_instance
  have ex := marginal P H.history pre s post eq H.radius (fun i => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1)
  have ev := (measurePreserving_snd (μ:=ρ) (ν:=batchLaw P l s)).comp ex
  filter_upwards [ev.quasiMeasurePreserving.ae (Lax641446Proofs.ScoreHistory.deletion P l s)] with z h d w
  exact h _ w true d

private def preceding (js : List Stage) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => Lax641446.HistoryNoise.budget js r j

private theorem base_bound (H : Plan U k) (P : Sampler M k) (j : ℕ) :
    ∀ᵐ z ∂law H P, ∀ w t, |base H.history j t z w|≤2*(H.history.map (fun q => (q.count:ℝ)*|q.scale|)).sum+preceding H.history H.radius j := by
  let μ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  let η := Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius
  have hs := Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history
  have hn := Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius (fun i => ((Lax641446Proofs.FundedHistory.stages H).2.2.2 i).1)
  have : IsProbabilityMeasure μ := hs.1
  have : IsProbabilityMeasure η := hn.1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=η)).ae hs.2,(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=η)).ae hn.2] with z hz hr w t
  apply (abs_add_le ..).trans (add_le_add (hz Fin.elim0 t w) ?_)
  cases j with
  | zero => exact (abs_zero).le
  | succ j => exact (hr Fin.elim0 z.1.2 w j).1

private theorem previous_bound (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (p : ℝ) (m : ℕ) (hp : 0<p) (hm : 0<m) (fits : s.count*s.scale^2*p*m≤4) (r : ℕ → ℝ) (pos : ∀ i, 0<r i) (w : Assignment b) :
    let js := pre++s::post
    let j := pre.length
    let μ := (Lax641446.FrozenScoreExperiment.law P 0 js).prod (Lax641446.HistoryNoise.noiseLaw k 0 js r)
    (∫ z, |base js j (j+1) z w-base js j j z w| ∂μ)≤allocation p m s := by
  let js := pre++s::post
  let j := pre.length
  let σ := worldLaw P 0 js
  let η := Lax641446.HistoryNoise.noiseLaw k 0 js r
  have : IsProbabilityMeasure σ := Lax641446Proofs.ScoreHistory.probability P 0 js
  have : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) k 0 js r pos).1
  let d (x : World M k 0 js) := after Fin.elim0 js (j+1) x w-after Fin.elim0 js j x w
  have up := Lax641446Proofs.HistorySplit.update P Fin.elim0 pre s post p m hp hm fits w
  have eq (z : WorldPair M k js) : |base js j (j+1) z w-base js j j z w|=|d z.1.2| := by
    dsimp only [base,Lax641446.FrozenScoreExperiment.score,Pi.add_apply,d]; rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  change (∫ z, |base js j (j+1) z w-base js j j z w| ∂(σ.prod σ).prod η)≤_
  rw [integral_congr_ae (μ:=(σ.prod σ).prod η) (Eventually.of_forall eq)]
  let f (z : WorldPair M k js) := z.1.2
  have pres : MeasurePreserving f ((σ.prod σ).prod η) σ := (measurePreserving_snd (μ:=σ) (ν:=σ)).comp measurePreserving_fst
  have md : Measurable (fun z => |d z|) := continuous_abs.measurable.comp up.1
  change (∫ z, |d (f z)| ∂(σ.prod σ).prod η)≤_
  rw [←integral_map pres.measurable.aemeasurable md.aestronglyMeasurable,pres.map_eq]
  exact up.2.2

theorem compare_raw (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count))) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : limit H pre.length s≤R) :
    let j := pre.length
    let Λ := (2^(endSize k 0 pre):ℕ)*(15/(8*H.radius j))
    ∃ V : Scheme b a, Lax641446.HistoryPrices.Accounts V
      (Lax641446.HistoryPrices.projection H pre s post eq erased (law H P)) ∧
      V.bounded R ∧ V.raw (fun _ _ => 1)=Λ ∧
      (∀ w, V.raw (fun X Y => |X w-Y w|)≤Λ*(displacement U.p U.stages s erased+H.radius (j+1))) ∧
      ∀ h : Score b → Bool, Measurable h →
        (∫ z, defect H.history pre s post eq erased (H.radius j) (H.radius (j+1)) h z ∂law H P)≤V.raw (fun X Y => disagree (h X) (h Y)) := by
  let j := pre.length
  let l := endSize k 0 pre
  let μ := law H P
  have params := Lax641446Proofs.FundedHistory.stages H
  have pos i := (params.2.2.2 i).1
  have hs := Lax641446Proofs.FrozenScoreExperiment.bounds P 0 H.history
  have hn := Lax641446Proofs.HistoryNoise.support (M:=M) k 0 H.history H.radius pos
  have : IsProbabilityMeasure μ := by
    have := hs.1; have := hn.1; unfold μ law; infer_instance
  have f := facts H P pre s post eq erased fit
  let X : Lax641446.ProjectionComparisons.State b a (2^l-1) (2^(nextSize k l s)) (WorldPair M k H.history) :=
    ⟨μ,inferInstance,(fun z => Lax641446Proofs.CumulativeComparison.names H fit z false),
      (measurable_of_finite (fun n : Lax641446.NamedComparison.Lists b a => n false)).comp (Lax641446Proofs.CumulativeComparison.named H fit),
      base H.history j (j+1),coarse H.history pre s post eq erased,base_m H P j (j+1),f.1,refined H.history pre s post eq,f.2.1,parentIndex k pre s,
      (fun z w v same => ⟨(base_rows H fit j (j+1) z w v same).1,f.2.2 z w v same⟩)⟩
  let B := 2*(H.history.map (fun q => (q.count:ℝ)*|q.scale|)).sum+preceding H.history H.radius j
  have db := deleted_bound H P pre s post eq
  have good : ∀ᵐ z ∂μ, ∀ w, max |X.fine z w| |X.coarse z w| +H.radius j+H.radius (j+1)≤R := by
    filter_upwards [base_bound H P j,db] with z hb hd w
    apply le_trans _ room
    change max |base H.history j (j+1) z w| |coarse H.history pre s post eq erased z w|+_+_≤B+s.count*|s.scale|+_+_
    apply add_le_add_left _; apply add_le_add_left _; apply max_le
    · exact (hb w (j+1)).trans (le_add_of_nonneg_right (by positivity))
    · cases erased with
      | none => exact (hb w j).trans (le_add_of_nonneg_right (by positivity))
      | some d =>
        have cnt : (d.card:ℝ)≤s.count := by exact_mod_cast (Fintype.card_fin s.count ▸ Finset.card_le_univ d)
        exact (abs_sub ..).trans (add_le_add (hb w (j+1)) ((hd d w).trans (mul_le_mul_of_nonneg_right cnt (abs_nonneg _))))
  obtain ⟨V,rep,bound,mass,truth,low⟩ := Lax641446Proofs.ProjectionComparisons.realized_raw X (H.radius j) (H.radius (j+1)) (pos j) (pos _) R good
  have count : 2^l-1+1=2^l := by have q : 0<2^l := Nat.pow_pos (by decide); omega
  rw [count] at mass truth
  refine ⟨V,rep,bound,mass,?_,low⟩
  intro w
  apply (truth w).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pos j).le)))
  apply add_le_add_left
  cases erased with
  | none =>
    have fs := (params.2.2.1 s (by rw [eq]; simp)).1
    have le := previous_bound P pre s post U.p U.stages U.p_pos U.stages_pos fs H.radius pos w
    change (∫ z, |base H.history j (j+1) z w - base H.history j j z w| ∂μ)≤allocation U.p U.stages s
    let value (js : List Stage) := ∫ z : WorldPair M k js, |base js j (j+1) z w-base js j j z w| ∂(Lax641446.FrozenScoreExperiment.law P 0 js).prod (Lax641446.HistoryNoise.noiseLaw k 0 js H.radius)
    exact (congrArg value eq).le.trans le
  | some d =>
    let Δ (z : WorldPair M k H.history) := |X.fine z w-X.coarse z w|
    have meas : Measurable Δ := continuous_abs.measurable.comp (((measurable_pi_apply w).comp X.fine_m).sub ((measurable_pi_apply w).comp X.coarse_m))
    have cap : ∀ᵐ z ∂μ, Δ z≤d.card*|s.scale| := db.mono fun z hz => by
      let q := extract H.history pre s post eq z
      change |base H.history j (j+1) z w - (base H.history j (j+1) z w-selected q.1 s true d q.2 w)|≤_
      rw [sub_sub_cancel]; exact hz d w
    have it := Integrable.of_bound meas.aestronglyMeasurable _ (cap.mono fun z hz => by simpa only [Δ,Real.norm_eq_abs,abs_abs] using hz)
    exact (integral_mono_ae it (integrable_const _) cap).trans_eq (by simp [Lax641446.HistoryProjection.displacement])

/--
---
conclusion: Lax641446.HistoryProjection.compare
---
Both scores read the two terminal query lists. The refined label also
recovers every deleted trial contribution. Draw the distinguished
parent coordinate from its absolute derivative measure and use the
same preceding noises on both sides. At a witness these common terms
cancel. The remaining displacement is bounded by the fresh batch
estimate or by the number of removed slots times their scale.
-/
theorem compare (H : Plan U k) (P : Sampler M k) (pre : List Stage) (s : Stage) (post : List Stage)
    (eq : H.history=pre++s::post) (erased : Option (Finset (Fin s.count))) (a R : ℕ)
    (fit : endSize k 0 H.history+endSize k 0 H.history≤a) (room : limit H pre.length s≤R) :
    let j := pre.length
    let Λ := (2^(endSize k 0 pre):ℕ)*(15/(8*H.radius j))
    ∃ V : Scheme b a, V.bounded R ∧ V.raw (fun _ _ => 1)=Λ ∧
      (∀ w, V.raw (fun X Y => |X w-Y w|)≤Λ*(displacement U.p U.stages s erased+H.radius (j+1))) ∧
      ∀ h : Score b → Bool, Measurable h →
        (∫ z, defect H.history pre s post eq erased (H.radius j) (H.radius (j+1)) h z ∂law H P)≤V.raw (fun X Y => disagree (h X) (h Y)) := by
  obtain ⟨V,_,rest⟩ := compare_raw H P pre s post eq erased a R fit room
  exact ⟨V,rest⟩

end
end Lax641446Proofs.HistoryProjection
