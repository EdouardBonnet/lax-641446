import Lax641446.PredicateSignal
import Lax641446Proofs.SharedLookupKernel

namespace Lax641446Proofs.PredicateSignal
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedStages
open Lax641446.GradientEnvelope Lax641446.PrimaryPresentations Lax641446.WidthThreshold
open Lax641446.FiniteWeights Lax641446.EntropyRounding Lax641446.FormulaCapture
open Lax641446.ScoreCells Lax641446.ScoreKeys Lax641446.CoarseBackground Lax641446.ScoreCapture
open Lax641446.ExteriorCoordinates Lax641446.SharedLookupKernel Lax641446.DeletedBackgrounds
open Lax641446.PredicateSignal Lax641446.ScoreMarginals Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private instance rawPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

private theorem frozen_m (js : List Stage) : Measurable (frozenScore (b:=b) (k:=k) js) := by
  apply measurable_pi_lambda
  intro w
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  let j := halvesEquiv (halves js) (.inl i)
  exact (measurable_const.mul (measurable_pi_apply (j,true))).mul
    ((measurable_of_finite (fun p : Program b k => indicator (p.eval w))).comp (measurable_pi_apply (j,false)))

private theorem translateLaw (t : Test H M) (P : Sampler M k) (x : Labels b k H.history) :
    let κ := kernel P Fin.elim0 t.pre t.stage t.post (0 : Score b) H.radius (t.stage.count-1)
    MeasurePreserving (frozenScore H.history x + ·) κ (backgroundLaw t P x) := by
  let n := t.stage.count-1
  let B := frozenScore H.history x
  let V := contribution (M:=M) (k:=k) Fin.elim0 t.pre t.stage t.post
  let g := fun z : Outside M k 0 t.pre t.stage t.post × (Fin n → One M k 0 t.pre) =>
    background Fin.elim0 t.pre t.stage t.post (0 : Score b) z.1+∑ j, V z.1 (z.2 j)
  have gm : Measurable g := Lax641446Proofs.DeletedBackgrounds.score_m (n:=n) _ _
    (Lax641446Proofs.CoarseBackground.background_m P _ _ _ _ _) (Lax641446Proofs.CoarseBackground.contribution_m P _ _ _ _)
  have add : Measurable (B+·) := measurable_const.add measurable_id
  refine ⟨add,?_⟩
  unfold backgroundLaw Lax641446.CoarseBackground.kernel
  rw [Measure.map_map add gm]
  congr 1
  funext z
  change B+(background Fin.elim0 t.pre t.stage t.post 0 z.1+∑ j, V z.1 (z.2 j))=
    background Fin.elim0 t.pre t.stage t.post B z.1+∑ j, V z.1 (z.2 j)
  simp only [background,zero_add,add_assoc]

theorem response_regular (t : Test H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (r : Predicate b) :
    Regular (fun z : Labels b k H.history × ℝ => Lax641446.SharedLookupKernel.response t P h z.1 r z.2) := by
  let κ := kernel P Fin.elim0 t.pre t.stage t.post (0 : Score b) H.radius (t.stage.count-1)
  have radii := fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1
  have pr : IsProbabilityMeasure κ := Lax641446Proofs.CoarseBackground.kernel_probability P _ _ _ _ _ _ radii _
  let v := fun z : (Labels b k H.history × ℝ) × Score b =>
    indicator (h (translate t.stage.scale z.1.2 r (frozenScore H.history z.1.1 + z.2)))
  have m : Measurable (fun z : (Labels b k H.history × ℝ) × Score b =>
      translate t.stage.scale z.1.2 r (frozenScore H.history z.1.1+z.2)) := by
    apply measurable_pi_lambda
    intro w
    exact (((measurable_pi_apply w).comp ((frozen_m H.history).comp (measurable_fst.comp measurable_fst))).add
      ((measurable_pi_apply w).comp measurable_snd)).add ((measurable_const.mul (measurable_snd.comp measurable_fst)).mul measurable_const)
  have reg : Regular v := Lax641446Proofs.PrimaryHistories.boolean_regular _ (mh.comp m)
  have eq (x : Labels b k H.history) (a : ℝ) : (∫ y, v ((x,a),y) ∂κ)=value t P h x r a :=
    Lax641446Proofs.PrimaryPresentations.pushed (translateLaw t P x) (fun B => indicator (h (translate t.stage.scale a r B))) ((measurable_of_finite indicator).comp
      (mh.comp (measurable_pi_lambda _ fun w => (measurable_pi_apply w).add measurable_const)))
  have rv := Lax641446Proofs.PrimaryHistories.regular_average κ reg
  have vv : (fun z : Labels b k H.history × ℝ => ∫ y, v (z,y) ∂κ) =
      fun z => value t P h z.1 r z.2 := funext fun ⟨x,a⟩ => eq x a
  rw [vv] at rv
  have avg := Lax641446Proofs.PrimaryHistories.regular_average Lax641446.PrimaryScoreLaw.amplitude rv
  have c := (rv.sub (avg.comp measurable_fst)).scale (t.stage.scale:ℝ)⁻¹
  simpa only [Lax641446.SharedLookupKernel.response,div_eq_inv_mul] using c

/--
---
conclusion: Lax641446.PredicateSignal.measurable
---
Absorb the exterior into a translation of the zero-exterior score
law. The integrand is a bounded jointly measurable lookup of the
exterior, amplitude and random background. Integrate the background,
then subtract the independent amplitude average.
-/
theorem measurable (t : Test H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (r : Predicate b) :
    Measurable (fun z : Labels b k H.history × ℝ => Lax641446.SharedLookupKernel.response t P h z.1 r z.2) := (response_regular t P h mh r).1

private def trial (t : Test H M) (P : Sampler M k) (h : Score b → Bool) (γ B : ℝ)
    (x : Labels b k H.history) (z : Program b k × ℝ) : ℝ :=
  if outer H P h x≤B then
    if γ≤|Lax641446.SharedLookupKernel.response t P h x z.1.eval z.2| then 1 else 0
  else 0

private theorem trial_regular (t : Test H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (mv : Measurable (outer H P h)) (γ B : ℝ) : Regular (Function.uncurry (trial t P h γ B)) := by
  have mm : Measurable (fun z : Program b k × Labels b k H.history × ℝ =>
      Lax641446.SharedLookupKernel.response t P h z.2.1 z.1.eval z.2.2) :=
    measurable_from_prod_countable_right (fun p => Lax641446.PredicateSignal.measurable t P h mh p.eval)
  have mr := mm.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨Measurable.ite (measurableSet_le (mv.comp measurable_fst) measurable_const)
    (Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp mr)) measurable_const measurable_const)
    measurable_const,1,?_⟩
  rintro ⟨x,z⟩
  dsimp only [Function.uncurry,trial]
  split <;> (try split) <;> norm_num

private theorem conditioned (t : Test H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (mv : Measurable (outer H P h)) (γ B : ℝ) (l : Slot (halves H.history)) (live : l∉exterior H.history)
    (x : Labels b k H.history) :
    reveal (raw P.primary) (Lax641446.GradientEnvelope.fixed H.history)
      (fun y => trial t P h γ B y (y (l,false),y (l,true))) x=mass t P h γ B x := by
  let S := Lax641446.GradientEnvelope.fixed H.history
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let pr := (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure
  let amps := Lax641446.PrimaryScoreLaw.amplitude
  let pair := fun z : Labels b k H.history => (z (l,false),z (l,true))
  have prlaw : IsProbabilityMeasure pr := inferInstanceAs (IsProbabilityMeasure (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure)
  have plaw : MeasurePreserving pair η (pr.prod amps) :=
    (measurePreserving_eval (fun _ : Slot (halves H.history) => pr.prod amps) l).comp (Lax641446Proofs.PrimaryHistories.pairLabels P H.history)
  have reg := (trial_regular t P h mh mv γ B).comp ((measurable_const (a:=x)).prodMk measurable_id)
  have slip (y : Labels b k H.history) :
      trial t P h γ B (splice S x y) (pair (splice S x y))=trial t P h γ B x (pair y) := by
    have ol : outer H P h (splice S x y)=outer H P h x :=
      Lax641446Proofs.GradientEnvelope.reveal_splice μ (Finset.Subset.refl S) _ x y
    have eq : frozenScore H.history (splice S x y)=frozenScore H.history x := by
      apply Lax641446Proofs.SharedLookupKernel.same_frozen (H:=H)
      intro u hu d
      have keep : (u,d)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      exact if_pos keep
    have no (d : Bool) : (l,d)∉S := by simpa [S,Lax641446.GradientEnvelope.fixed] using live
    have new : pair (splice S x y)=pair y := by simp only [pair,splice,if_neg (no false),if_neg (no true)]
    simp only [trial,ol,new,Lax641446.SharedLookupKernel.response,Lax641446Proofs.SharedLookupKernel.value_frozen t P h _ x eq]
    rfl
  change (∫ y, trial t P h γ B (splice S x y) (pair (splice S x y)) ∂η)=_
  simp only [slip]
  rw [Lax641446Proofs.PrimaryPresentations.pushed plaw (trial t P h γ B x) reg.1,
    integral_prod (trial t P h γ B x) (reg.integrable _),
    Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  by_cases cap : outer H P h x≤B
  · simp only [Lax641446.PredicateSignal.mass,trial,if_pos cap,←P.primary_law,Lax641446Proofs.PrefixLaws.mean_map,
      indicator,decide_eq_true_eq]
    rfl
  · simp [Lax641446.PredicateSignal.mass,trial,cap,Lax641446.EntropyRounding.mean]

/--
---
conclusion: Lax641446.PredicateSignal.distribution
---
Fix a slot and reveal the exterior. Each exterior coordinate survives
the splice, and both coordinates of the chosen slot are fresh. Pushing
their product law through predicate evaluation gives the conjunction
law and the independent amplitude law. Every slot gives the same
conditional probability, so integrating the uniform index preserves it.
-/
theorem distribution (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h)
    (mv : Measurable (outer H P h)) (j : Fin U.stages) (γ B : ℝ) :
    let η := Measure.pi (raw (h:=halves H.history) P.primary)
    Integrable (mass (D.test j) P h γ B) η ∧ Lax641446.SelectedStage.chance D P h j γ B =
      ∫ x, mass (D.test j) P h γ B x ∂η := by
  let t := D.test j
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let S := Lax641446.GradientEnvelope.fixed H.history
  let l := fun i : Fin t.count => D.slot ⟨j,i⟩
  let f := fun (i : Fin t.count) (y : Labels b k H.history) => trial t P h γ B y (y (l i,false),y (l i,true))
  have live (i : Fin t.count) : l i∉exterior H.history := by
    change Lax641446.RedrawnSlot.label (D.test j) i∉_
    rw [D.labels ⟨j,i⟩]
    exact Lax641446Proofs.ExteriorCoordinates.outside_frozen H.history (D.indices ⟨j,i⟩)
  have rf (i : Fin t.count) : Regular (f i) := by
    let obs (y : Labels b k H.history) : Program b k × ℝ := (y (l i,false),y (l i,true))
    have mo : Measurable obs := (measurable_pi_apply (l i,false)).prodMk (measurable_pi_apply (l i,true))
    exact (trial_regular t P h mh mv γ B).comp (g:=fun y => (y,obs y)) (measurable_id.prodMk mo)
  have eq (i : Fin t.count) : reveal μ S (f i)=mass t P h γ B :=
    funext (conditioned t P h mh mv γ B (l i) (live i))
  have avg (i : Fin t.count) : (∫ y, f i y ∂η)=∫ x, mass t P h γ B x ∂η := by
    rw [←eq i]
    exact (Lax641446Proofs.ScoreMarginals.expectation μ S (rf i)).symm
  have i0 : Fin t.count := ⟨0,t.pos⟩
  refine ⟨by rw [←eq i0]; exact (Lax641446Proofs.ScoreMarginals.regular_reveal μ S (rf i0)).integrable η,?_⟩
  let A : Set (Fin t.count × Labels b k H.history) :=
    {z | γ ≤ |Lax641446.SelectedStage.coarse D P h j z.1 z.2| ∧ outer H P h z.2≤B}
  have signal (i : Fin t.count) := Lax641446.SharedLookupKernel.common D P h mh j i
  have ident : A.indicator (1 : (Fin t.count × Labels b k H.history) → ℝ)=Function.uncurry f := by
    funext z
    rcases z with ⟨i,y⟩
    change A.indicator (1 : (Fin t.count × Labels b k H.history) → ℝ) (i,y)=
      (if outer H P h y≤B then (if γ≤|Lax641446.SharedLookupKernel.response t P h y (y (l i,false)).eval (y (l i,true))| then 1 else 0) else 0)
    have hsig : Lax641446.SelectedStage.coarse D P h j i y=
        Lax641446.SharedLookupKernel.response t P h y (y (l i,false)).eval (y (l i,true)) := signal i y
    rw [←hsig]
    by_cases cap : outer H P h y≤B
    · rw [if_pos cap]
      by_cases high : γ≤|Lax641446.SelectedStage.coarse D P h j i y|
      · rw [if_pos high,Set.indicator_of_mem (show (i,y)∈A from ⟨high,cap⟩)]
        rfl
      · rw [if_neg high,Set.indicator_of_notMem (show (i,y)∉A from fun hz => high hz.1)]
    · rw [if_neg cap,Set.indicator_of_notMem (show (i,y)∉A from fun hz => cap hz.2)]
  have ma : MeasurableSet A := by
    have set_eq : A={z | Function.uncurry f z=1} := by
      ext z
      change z∈A ↔ Function.uncurry f z=1
      have link := congrFun ident z
      by_cases ok : z∈A
      · exact ⟨fun _ => link.symm.trans (Set.indicator_of_mem ok _),fun _ => ok⟩
      · have zero : Function.uncurry f z=0 := link.symm.trans (Set.indicator_of_notMem ok _)
        simp only [ok,zero,zero_ne_one]
    rw [set_eq]
    have meas : Measurable (Function.uncurry f) := measurable_from_prod_countable_right (fun i => (rf i).1)
    exact measurableSet_eq_fun meas measurable_const
  have pr : IsProbabilityMeasure t.indexLaw := by unfold Test.indexLaw; infer_instance
  have pη : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (raw (h:=halves H.history) P.primary)))
  have reg : Integrable (Function.uncurry f) (t.indexLaw.prod η) := by
    rw [←ident]
    exact (integrable_const 1).indicator ma
  change (t.indexLaw.prod η).real A=_
  rw [←integral_indicator_one ma,ident,integral_prod _ reg]
  change (∫ i, (∫ y, f i y ∂η) ∂t.indexLaw)=_
  simp only [avg,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  rfl


/--
---
conclusion: Lax641446.PredicateSignal.good_stage
---
Choose the stage with the certified orientation bound and projected
signal. Its exterior envelope is measurable. Substituting the exact
independent predicate and amplitude distribution in the good-stage
event gives the required signal integral with the same constants.
-/
theorem good_stage {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Lax641446.FormulaComparisons.Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (positive : 0<Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)
    (low : Lax641446.FormulaComparisons.Estimates Z.plan (Z.tests F) h (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)) :
    let H := Z.plan
    let P := (Z.tests F).sampler
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
    let M := (Z.tests F).M
    let η := Measure.pi (raw (h:=halves H.history) P.primary)
    ∃ (D : Family H M) (j : Fin Z.calibration.stages) (d : Lax641446.GradientChain.Frame H j),
      Lax641446.SelectedStage.orientationCost H P h d≤Z.calibration.delta*ν ∧
      Integrable (Lax641446.PredicateSignal.mass (D.test j) P h (Lax641446.FormulaSchedule.gamma q) M.bound) η ∧
        Lax641446.FormulaSchedule.intensity q*M.p*ν ≤
          ∫ x, Lax641446.PredicateSignal.mass (D.test j) P h (Lax641446.FormulaSchedule.gamma q) M.bound x ∂η := by
  let P := (Z.tests F).sampler
  let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
  obtain ⟨D,j,d,orient,signal⟩ := Lax641446.SelectedStage.exists_stage Z F h mh positive low
  have mv := (Lax641446.GradientEnvelope.means Z F h mh ν low).2.1
  have eq := Lax641446.PredicateSignal.distribution D P h mh mv j (Lax641446.FormulaSchedule.gamma q) (Lax641446.FormulaSchedule.clip q)
  refine ⟨D,j,d,orient,?_,?_⟩
  · rw [(Z.tests F).bound_eq]
    exact eq.1
  · rw [(Z.tests F).bound_eq,(Z.tests F).hit_eq]
    exact signal.trans_eq eq.2

end
end Lax641446Proofs.PredicateSignal
