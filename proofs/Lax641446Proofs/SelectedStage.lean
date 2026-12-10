import Lax641446.SelectedStage
import Lax641446Proofs.StageFirstMoment

namespace Lax641446Proofs.SelectedStage
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.SharedStages
open Lax641446.FormulaComparisons Lax641446.GradientChain Lax641446.GradientEnvelope Lax641446.PrimaryPresentations
open Lax641446.ScoreStageOrientation Lax641446.FormulaCapture Lax641446.SelectedStage Lax641446.ScoreCapture
open Lax641446.ScoreMarginals Lax641446.ClippedMoments Lax641446.GoodScoreStage Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨u,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

private instance indexPr (D : Test H M) : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance

private theorem reg_abs {X : Type} [MeasurableSpace X] {f : X → ℝ} (rf : Regular f) : Regular (fun x => |f x|) :=
  ⟨continuous_abs.measurable.comp rf.1,rf.2.choose,fun x => (abs_abs _).le.trans (rf.2.choose_spec x)⟩

private theorem reg_div {X : Type} [MeasurableSpace X] {f : X → ℝ} (rf : Regular f) (s : ℝ) : Regular (fun x => f x/s) := by
  simpa only [div_eq_inv_mul] using rf.scale s⁻¹

private theorem reg_ind {X : Type} [MeasurableSpace X] {f : X → ℝ} (rf : Regular f) {A : Set X} (ma : MeasurableSet A) : Regular (A.indicator f) := by
  refine ⟨rf.1.indicator ma,|rf.2.choose|,fun x => ?_⟩
  by_cases hx : x∈A
  · exact (Set.indicator_of_mem hx f) ▸ (rf.2.choose_spec x).trans (le_abs_self _)
  · simp [Set.indicator_of_notMem hx]

private theorem reg_rows {I X : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace X]
    (f : I → X → ℝ) (hf : ∀ i, Regular (f i)) : Regular (Function.uncurry f) := by
  choose C cap using fun i => (hf i).2
  refine ⟨measurable_from_prod_countable_right (fun i => (hf i).1),∑ i, |C i|,fun z => ?_⟩
  exact ((cap z.1 z.2).trans (le_abs_self _)).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ z.1))

private def projected (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (B : ℝ) (j : Fin U.stages)
    (i : Fin (D.test j).count) (x : Labels b k H.history) :=
  D.project P (clipped D P h B) ⟨j,i⟩ x/(D.test j).stage.scale

private def support (D : Family H M) (j : Fin U.stages) (i : Fin (D.test j).count) : Set (Labels b k H.history) :=
  {x | |x (D.slot ⟨j,i⟩,true)|≤1}

private def trimmed (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (B : ℝ) (j : Fin U.stages) (i : Fin (D.test j).count) :=
  (support D j i).indicator (projected D P h B j i)

private theorem support_m (D : Family H M) (j : Fin U.stages) (i : Fin (D.test j).count) : MeasurableSet (support D j i) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply (D.slot ⟨j,i⟩,true))) measurable_const

private theorem agree (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (B : ℝ) (j : Fin U.stages) (i : Fin (D.test j).count) :
    ∀ᵐ x ∂Measure.pi (raw (h:=halves H.history) P.primary), trimmed D P h B j i x=projected D P h B j i x := by
  have sup : ∀ᵐ x ∂Measure.pi (raw (h:=halves H.history) P.primary), x∈support D j i :=
    (measurePreserving_eval (raw (h:=halves H.history) P.primary) (D.slot ⟨j,i⟩,true)).quasiMeasurePreserving.ae Lax641446Proofs.PrimaryScoreLaw.amplitude_support
  exact sup.mono (fun x hx => Set.indicator_of_mem hx _)

private theorem regs (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (B : ℝ)
    (mA : MeasurableSet (kept H P h B)) (j : Fin U.stages) (i : Fin (D.test j).count) :
    Regular (coarse D P h j i) ∧ Regular (projected D P h B j i) ∧ Regular (trimmed D P h B j i) := by
  let s := (D.test j).stage.scale
  let μ := raw (h:=halves H.history) P.primary
  let S := both (exterior H.history) (D.slot ⟨j,i⟩)
  let rv := fun v => Lax641446Proofs.SharedStages.response_regular D P h mh v ⟨j,i⟩
  have c : Regular (coarse D P h j i) := reg_div (Lax641446Proofs.ScoreMarginals.regular_reveal μ S (rv false)) s
  have e : Regular (projected D P h B j i) := reg_div (Lax641446Proofs.ScoreMarginals.regular_reveal μ S (reg_ind (rv true) mA)) s
  exact ⟨c,e,reg_ind e (support_m D j i)⟩

private theorem uniform (t : Test H M) (η : Measure (Labels b k H.history)) [IsProbabilityMeasure η]
    (f : Fin t.count → Labels b k H.history → ℝ) (rf : ∀ i, Regular (f i)) :
    (∫ z, f z.1 z.2 ∂t.indexLaw.prod η)=(∑ i, ∫ x, f i x ∂η)/t.count := by
  have joint : Integrable (fun z : Fin t.count × Labels b k H.history => f z.1 z.2) (t.indexLaw.prod η) := (reg_rows f rf).integrable _
  rw [integral_prod _ joint,Test.indexLaw,Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  simp only [Lax641446.EntropyRounding.mean,Lax641446.FourCalibration.uniform,Fintype.card_fin,←Finset.mul_sum,div_eq_inv_mul,mul_one]

private def observation (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (B : ℝ)
    (mA : MeasurableSet (kept H P h B)) (mv : Measurable (outer H P h)) (j : Fin U.stages) : Observation where
  Ω := Fin (D.test j).count × Labels b k H.history
  measurable := inferInstance
  law := (D.test j).indexLaw.prod (Measure.pi (raw (h:=halves H.history) P.primary))
  probability := inferInstance
  coarse := Function.uncurry (coarse D P h j)
  clipped := Function.uncurry (trimmed D P h B j)
  exterior := fun z => outer H P h z.2
  coarse_m := (reg_rows _ (fun i => (regs D P h mh B mA j i).1)).1
  clipped_m := (reg_rows _ (fun i => (regs D P h mh B mA j i).2.2)).1
  exterior_m := mv.comp measurable_snd
  difference_int := ((reg_rows _ (fun i => (regs D P h mh B mA j i).2.2)).sub
    (reg_rows _ (fun i => (regs D P h mh B mA j i).1))).sq.integrable _

private theorem moments (D : Family H M) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) (B : ℝ)
    (mA : MeasurableSet (kept H P h B)) (mv : Measurable (outer H P h)) (j : Fin U.stages) :
    let Z := observation D P h mh B mA mv j
    let f := D.project P (clipped D P h B)
    let g := D.project P (D.response P h false)
    Z.second=stageMoment D P f j ∧ Z.distance=stageMoment D P (fun i x => f i x-g i x) j := by
  let t := D.test j
  let η := Measure.pi (raw (h:=halves H.history) P.primary)
  let b := trimmed D P h B j
  let a := projected D P h B j
  let g := coarse D P h j
  let r := regs D P h mh B mA j
  have sd i := integral_congr_ae ((agree D P h B j i).mono (fun x eq => congrArg (fun v : ℝ => v^2) eq))
  have df (i) : (∫ x, (b i x-g i x)^2 ∂η) = ∫ x, ((D.project P (clipped D P h B) ⟨j,i⟩ x-
      D.project P (D.response P h false) ⟨j,i⟩ x)/t.stage.scale)^2 ∂η := by
    apply integral_congr_ae
    filter_upwards [agree D P h B j i] with x eq
    change (trimmed D P h B j i x-coarse D P h j i x)^2=_
    rw [eq,sub_div]; rfl
  constructor
  · change (∫ z, (b z.1 z.2)^2 ∂t.indexLaw.prod η)=_
    rw [uniform t η (fun i x => (b i x)^2) (fun i => (r i).2.2.sq)]
    unfold stageMoment
    exact congrArg (·/(t.count:ℝ)) (Finset.sum_congr rfl (fun i _ => sd i))
  · change (∫ z, (b z.1 z.2-g z.1 z.2)^2 ∂t.indexLaw.prod η)=_
    rw [uniform t η (fun i x => (b i x-g i x)^2) (fun i => ((r i).2.2.sub (r i).1).sq)]
    exact congrArg (·/(t.count:ℝ)) (Finset.sum_congr rfl (fun i _ => df i))

private theorem projected_bounds {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h) (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) h ν)
    (B : ℝ) (hb : 0<B) (D : Family Z.plan (Z.tests F).M) (j : Fin Z.calibration.stages)
    (mA : MeasurableSet (kept Z.plan (Z.tests F).sampler h B)) (mv : Measurable (outer Z.plan (Z.tests F).sampler h)) :
    let O := observation D (Z.tests F).sampler h mh B mA mv j
    (∀ z, |O.clipped z|≤8*B) ∧ (∀ z, B<O.exterior z → O.clipped z=0) ∧
      O.first≤Lax641446.FormulaSchedule.moment q*Z.calibration.common.hit*ν := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let t := D.test j
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let s := t.stage.scale
  let S := fun i => both (exterior H.history) (D.slot ⟨j,i⟩)
  let b := fun i x => D.response P h true ⟨j,i⟩ x/s
  let A := kept H P h B
  let ff := fun i => A.indicator (b i)
  let w := trimmed D P h B j
  let rb := fun i => reg_div (Lax641446Proofs.SharedStages.response_regular D P h mh true ⟨j,i⟩) s
  let rf := fun i => reg_ind (rb i) mA
  have row (i x) : projected D P h B j i x=reveal μ (S i) (ff i) x := by
    change (∫ y, clipped D P h B ⟨j,i⟩ (splice (S i) x y) ∂η)/s = ∫ y, ff i (splice (S i) x y) ∂η
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hx : splice (S i) x y∈A
    · exact (congrArg (·/s) (Set.indicator_of_mem hx _)).trans (Set.indicator_of_mem hx (b i)).symm
    · rw [show clipped D P h B ⟨j,i⟩ (splice (S i) x y)=0 from Set.indicator_of_notMem hx _,zero_div]
      exact (Set.indicator_of_notMem hx _).symm
  obtain ⟨cap,first⟩ := Lax641446Proofs.StageFirstMoment.response Z F h mh ν hn low D j
  have frozen (i) : fixed H.history⊆S i := Finset.Subset.trans (Finset.subset_insert ..) (Finset.subset_insert ..)
  have same (i x y) : outer H P h (splice (S i) x y)=outer H P h x :=
    Lax641446Proofs.GradientEnvelope.reveal_splice μ (frozen i) _ x y
  have unit (i x) (ok : x∈support D j i) (y) : splice (S i) x y∈support D j i := by
    change |splice (S i) x y (D.slot ⟨j,i⟩,true)|≤1
    change |x (D.slot ⟨j,i⟩,true)|≤1 at ok
    simpa only [splice,if_pos (show (D.slot ⟨j,i⟩,true)∈S i from Finset.mem_insert_self ..)] using ok
  have per_cap (i x) : |w i x|≤8*B := by
    by_cases ok : x∈support D j i
    · rw [show w i x=projected D P h B j i x from Set.indicator_of_mem ok _,row]
      apply (norm_integral_le_of_norm_le_const (f:=fun y => ff i (splice (S i) x y)) (μ:=η) (C:=8*B) ?_).trans (by simp)
      filter_upwards with y
      by_cases yes : splice (S i) x y∈A
      · rw [show ff i (splice (S i) x y)=b i (splice (S i) x y) from Set.indicator_of_mem yes _]
        exact (cap i _ (unit i x ok y)).trans (mul_le_mul_of_nonneg_left yes.1 (by norm_num))
      · rw [show ff i (splice (S i) x y)=0 from Set.indicator_of_notMem yes _,norm_zero]
        positivity
    · rw [show w i x=0 from Set.indicator_of_notMem ok _,abs_zero]; positivity
  have cutoff (i x) (high : B<outer H P h x) : w i x=0 := by
    by_cases ok : x∈support D j i
    · rw [show w i x=projected D P h B j i x from Set.indicator_of_mem ok _,row]
      apply integral_eq_zero_of_ae
      filter_upwards with y
      exact Set.indicator_of_notMem (fun hx : splice (S i) x y∈A => (not_le_of_gt high) ((same i x y) ▸ hx.2)) _
    · exact Set.indicator_of_notMem ok _
  have lerow (i x) : |projected D P h B j i x|≤reveal μ (S i) (fun x => |b i x|) x := by
    rw [row]
    apply abs_integral_le_integral_abs.trans
    have m : Measurable (fun y : Labels _ _ H.history => splice (S i) x y) :=
      (Lax641446Proofs.ScoreMarginals.measurable_splice _).comp (measurable_const.prodMk measurable_id)
    apply integral_mono (((reg_abs (rf i)).comp m).integrable η) (((reg_abs (rb i)).comp m).integrable η)
    intro y
    change |ff i (splice (S i) x y)|≤|b i (splice (S i) x y)|
    by_cases hx : splice (S i) x y∈A
    · exact (congrArg abs (Set.indicator_of_mem hx _)).le
    · rw [show ff i (splice (S i) x y)=0 from Set.indicator_of_notMem hx _,abs_zero]; exact abs_nonneg _
  let regs' := regs D P h mh B mA j
  have per i : (∫ x, |w i x| ∂η)≤∫ x, |b i x| ∂η := by
    have eq := integral_congr_ae ((agree D P h B j i).mono fun x e => congrArg abs e)
    apply eq.le.trans
    apply (integral_mono (reg_abs (regs' i).2.1 |>.integrable η)
      ((Lax641446Proofs.ScoreMarginals.regular_reveal μ (S i) (reg_abs (rb i))).integrable η) (lerow i)).trans_eq
    exact Lax641446Proofs.ScoreMarginals.expectation μ (S i) (reg_abs (rb i))
  refine ⟨fun z => per_cap z.1 z.2,fun z => cutoff z.1 z.2,?_⟩
  change (∫ z, |w z.1 z.2| ∂t.indexLaw.prod η)≤_
  rw [uniform t η (fun i x => |w i x|) (fun i => reg_abs (regs' i).2.2)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr t.pos)).mpr
  exact ((Finset.sum_le_sum (fun i _ => per i)).trans first).trans_eq (by ring)

/--
---
conclusion: Lax641446.SelectedStage.exists_stage
---
Apply stage selection to the product of the uniform slot and the
independent labelled coordinates. The projected fine component has the
required cap and first moment, and its second moment and distance are
the clipped stage moments. Use the actual deleted-subbatch gradient for
the orientation. Its total defect is bounded on the same history.
-/
theorem exists_stage {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix) (F : Lax641446.GapReduction.Formula)
    (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (positive : 0<Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)
    (low : Estimates Z.plan (Z.tests F) h (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)) :
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
    let P := (Z.tests F).sampler
    ∃ (D : Family Z.plan (Z.tests F).M) (j : Fin Z.calibration.stages) (d : Frame Z.plan j),
      orientationCost Z.plan P h d≤Z.calibration.delta*ν ∧
        Lax641446.FormulaSchedule.intensity q*Z.calibration.common.hit*ν ≤
          chance D P h j (Lax641446.FormulaSchedule.gamma q) (Lax641446.FormulaSchedule.clip q) := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
  let B := Lax641446.FormulaSchedule.clip q
  have controls := Lax641446Proofs.FormulaSchedule.controls q hq
  obtain ⟨_,_,_,_,_,one,_,gamma,threshold,_⟩ := controls
  have pos : 0<B := lt_of_lt_of_le zero_lt_one one
  have mA := (Lax641446Proofs.GradientEnvelope.cutoff Z F h mh ν low B pos).1
  have mv := (Lax641446Proofs.GradientEnvelope.means Z F h mh ν low).2.1
  obtain ⟨D,signal,dist⟩ := Lax641446Proofs.ClippedMoments.signal Z F h mh low
  obtain ⟨d,_,_,sum⟩ := Lax641446Proofs.GradientChain.orientation Z F h mh ν low
  let O := observation D P h mh B mA mv
  let cost := fun j => orientationCost H P h (d j)
  have regular := fun j => projected_bounds Z F h mh ν positive.le low B pos D j mA mv
  have m := fun j => moments D P h mh B mA mv j
  have enough : (Z.calibration.stages:ℝ)*Lax641446.FormulaSchedule.firstSignal q*Z.calibration.common.hit*ν≤∑ j, (O j).second :=
    signal.trans_eq (Finset.sum_congr rfl fun j _ => (m j).1.symm)
  have close := (Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => (m j).2)).le.trans dist
  have nn (j) : 0≤cost j := integral_nonneg fun x => (Lax641446Proofs.ScoreStageOrientation.orientation
    (d j).parent (vector (M:=(Z.tests F).M) H h (j.val+1) x) (vector (M:=(Z.tests F).M) H h j.val x) ((d j).deleted h x)).1
  have c : 0<Lax641446.FormulaSchedule.firstSignal q := by unfold Lax641446.FormulaSchedule.firstSignal Lax641446.FormulaSchedule.capture; positivity
  have κ : 0≤Lax641446.FormulaSchedule.moment q := by unfold Lax641446.FormulaSchedule.moment Lax641446.FormulaSchedule.T; positivity
  obtain ⟨j,good,chance⟩ := Lax641446Proofs.GoodScoreStage.select Z.calibration.stages_pos O cost ν _ _ _ _ _ B _ positive Z.calibration.common.hit_pos c
    (show (0:ℝ)<Z.calibration.delta by exact_mod_cast Z.calibration.delta_pos) gamma.le pos κ Z.calibration.room threshold nn sum
    (fun j => (regular j).1) (fun j => (regular j).2.1) (fun j => (regular j).2.2) enough close
  exact ⟨D,j,d j,good,chance⟩

end
end Lax641446Proofs.SelectedStage
