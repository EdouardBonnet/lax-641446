import Lax641446.ClippedMoments
import Lax641446Proofs.GradientEnvelope

namespace Lax641446Proofs.ClippedMoments
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ScoreCapture Lax641446.FormulaCapture
open Lax641446.FormulaComparisons Lax641446.ScoreAmplitudeBounds Lax641446.ScoreMarginals
open Lax641446.SharedStages Lax641446.PrimaryPresentations Lax641446.ClippedMoments Lax641446.FiniteWeights
open Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

/--
---
conclusion: Lax641446.ClippedMoments.scaling
---
The amplitude response stored for each slot already includes its
stage scale. Removing that scale and averaging over the slots
divides the corresponding sum of squared responses by the product
of the slot count and the squared scale. Use both schedule bounds
on this product and sum over stages.
-/
theorem scaling (D : Family H M) (P : Sampler M k) (v : Index D.test → Labels b k H.history → ℝ) :
    U.stages*U.p/2*D.energy P v ≤ ∑ j, stageMoment D P v j ∧
      (∑ j, stageMoment D P v j) ≤ 2*U.stages*U.p*D.energy P v := by
  let μ := Measure.pi (raw (h:=halves H.history) P.primary)
  let a (j : Fin U.stages) := ∑ i : Fin (D.test j).count, ∫ x, (v ⟨j,i⟩ x)^2 ∂μ
  let den (j : Fin U.stages) := (D.test j).count*(D.test j).stage.scale^2
  have rep (j) : stageMoment D P v j=a j/den j := by
    simp only [stageMoment,a,den,μ,div_pow,integral_div,←Finset.sum_div,div_div]
    rw [mul_comm]
  have nn (j) : 0≤a j := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have per (j) : U.stages*U.p/2*a j≤stageMoment D P v j ∧ stageMoment D P v j≤2*U.stages*U.p*a j := by
    have hs := D.scale j
    change 1/2≤den j*U.p*U.stages ∧ den j*U.p*U.stages≤2 at hs
    have nz : 0<den j := by
      by_contra! hn
      have n := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn U.p_pos.le) (Nat.cast_nonneg U.stages)
      linarith only [n,hs.1]
    rw [rep]
    constructor
    · apply (le_div_iff₀ nz).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hs.2 (nn j)]
    · apply (div_le_iff₀ nz).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hs.1 (nn j)]
  have E : D.energy P v=∑ j, a j := by unfold Family.energy; rw [Fintype.sum_sigma]
  rw [E,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun j _ => (per j).1),Finset.sum_le_sum (fun j _ => (per j).2)⟩

private theorem reg_indicator {X : Type} [MeasurableSpace X] {A : Set X} (meas : MeasurableSet A) {f : X → ℝ} (r : Regular f) :
    Regular (A.indicator f) := by
  obtain ⟨mf,C,bd⟩ := r
  refine ⟨mf.indicator meas,|C|,fun x => ?_⟩
  by_cases m : x∈A
  · exact (Set.indicator_of_mem m f) ▸ (bd x).trans (le_abs_self _)
  · rw [Set.indicator_of_notMem m,abs_zero]; exact abs_nonneg _

private theorem lost (D : Family H M) (P : Sampler M k) (f : Labels b k H.history → ℝ) (rf : Regular f)
    (A : Set (Labels b k H.history)) (mA : MeasurableSet A)
    (fixed : ∀ x y, splice (background (exterior H.history)) x y∈A ↔ x∈A)
    (cap : ∀ x, localEnergy (raw P.primary) (exterior H.history) f x≤1/4) :
    D.energy P (fun i => Aᶜ.indicator (D.captured P f i))≤(Measure.pi (raw P.primary)).real Aᶜ := by
  let η := raw (h:=halves H.history) P.primary
  let μ := Measure.pi η
  let Fr := exterior H.history
  let S := background Fr
  let v (i : Slot (halves H.history)) := basic η Fr i f
  let Q (i : Slot (halves H.history)) (x) := (Aᶜ.indicator (v i) x)^2
  have rv i : Regular (v i) := Lax641446Proofs.SharedStages.basic_regular P H.history f rf i
  have rq i : Regular (Q i) := (reg_indicator mA.compl (rv i)).sq
  have row (i) (x) : reveal η S (Q i) x=Aᶜ.indicator (reveal η S (fun y => (v i y)^2)) x := by
    by_cases hx : x∈A
    · rw [Set.indicator_of_notMem (show x∉Aᶜ from fun no => no hx)]
      apply integral_eq_zero_of_ae
      filter_upwards with y
      change (Aᶜ.indicator (v i) (splice S x y))^2=0
      rw [Set.indicator_of_notMem (show splice S x y∉Aᶜ from fun no => no ((fixed x y).2 hx)),zero_pow (by decide : 2≠0)]
    · rw [Set.indicator_of_mem (show x∈Aᶜ from hx)]
      apply integral_congr_ae
      filter_upwards with y
      exact congrArg (·^2) (Set.indicator_of_mem (show splice S x y∈Aᶜ from fun m => hx ((fixed x y).1 m)) _)
  let m := fun i => ∫ x, Q i x ∂μ
  have zero (i) (mem : i∈Fr) : m i=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have eq := Lax641446Proofs.SharedStages.zero_frozen P H.history f i mem
    change (Aᶜ.indicator (v i) x)^2=0
    by_cases mem' : x∈Aᶜ
    · rw [Set.indicator_of_mem mem',show v i x=0 from eq x]; norm_num
    · rw [Set.indicator_of_notMem mem']; norm_num
  have exp (i) : m i=∫ x, reveal η S (Q i) x ∂μ := (Lax641446Proofs.ScoreMarginals.expectation η S (rq i)).symm
  have rr (i) := Lax641446Proofs.ScoreMarginals.regular_reveal η S (rq i)
  change (∑ i : Index D.test, m (D.slot i))≤μ.real Aᶜ
  rw [←Lax641446Proofs.SharedStages.live_sum D m zero]
  simp_rw [exp]
  rw [←integral_finsetSum _ (fun i _ => (rr i).integrable μ)]
  have ind := (integrable_const (μ:=μ) (1:ℝ)).indicator mA.compl
  apply (integral_mono (integrable_finsetSum _ (fun i _ => (rr i).integrable μ)) ind ?_).trans_eq (integral_indicator_one mA.compl)
  intro x
  simp only [row]
  by_cases mem : x∈Aᶜ
  · simp only [Set.indicator_of_mem mem]
    exact (cap x).trans (by norm_num)
  · simp [Set.indicator_of_notMem mem]

private theorem projection_distance (D : Family H M) (P : Sampler M k)
    (f g : Index D.test → Labels b k H.history → ℝ) (rf : ∀ i, Regular (f i)) (rg : ∀ i, Regular (g i)) :
    D.energy P (fun i x => D.project P f i x-D.project P g i x)≤D.energy P (fun i x => f i x-g i x) := by
  let η := raw (h:=halves H.history) P.primary
  let μ := Measure.pi η
  apply Finset.sum_le_sum
  intro i _
  let S := both (exterior H.history) (D.slot i)
  let d x := f i x-g i x
  have rd : Regular d := (rf i).sub (rg i)
  have pd := Lax641446Proofs.ScoreMarginals.regular_reveal η S rd
  have ps := Lax641446Proofs.ScoreMarginals.regular_reveal η S rd.sq
  have rep (x) : D.project P f i x-D.project P g i x=reveal η S d x := by
    have m : Measurable (fun y : Labels b k H.history => splice S x y) := (Lax641446Proofs.ScoreMarginals.measurable_splice S).comp (measurable_const.prodMk measurable_id)
    exact (integral_sub (((rf i).comp m).integrable μ) (((rg i).comp m).integrable μ)).symm
  simp_rw [rep]
  apply (integral_mono (pd.sq.integrable μ) (ps.integrable μ) ?_).trans_eq (Lax641446Proofs.ScoreMarginals.expectation η S rd.sq)
  intro x
  exact Lax641446Proofs.PrimaryHistories.square_average μ (rd.comp ((Lax641446Proofs.ScoreMarginals.measurable_splice S).comp (measurable_const.prodMk measurable_id)))

private theorem quadratic (D : Family H M) (P : Sampler M k) (f g h : Index D.test → Labels b k H.history → ℝ)
    (rf : ∀ i, Regular (f i)) (rg : ∀ i, Regular (g i)) (rh : ∀ i, Regular (h i))
    (a b : ℝ) (bound : ∀ i x, (f i x)^2≤a*(g i x)^2+b*(h i x)^2) :
    D.energy P f≤a*D.energy P g+b*D.energy P h := by
  let μ := Measure.pi (raw (h:=halves H.history) P.primary)
  unfold Family.energy
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have rg' := (rg i).sq.integrable μ
  have rh' := (rh i).sq.integrable μ
  apply (integral_mono ((rf i).sq.integrable μ) ((rg'.const_mul a).add (rh'.const_mul b)) (bound i)).trans_eq
  change (∫ x, a*(g i x)^2+b*(h i x)^2 ∂μ)=_
  rw [integral_add (rg'.const_mul a) (rh'.const_mul b),integral_const_mul,integral_const_mul]

/--
---
conclusion: Lax641446.ClippedMoments.signal
---
The conditional cap limits the initial energy lost on the common
exceptional event. On its complement the fine and initial responses
differ by the two funded amplitude errors. Conditional projection
contracts their squared distance. Compare the squared norms before
and after clipping, then use the scheduled scale conversion to pass
to the uniform stage and slot averages.
-/
theorem signal {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (h : Score (Z.tests F).bits → Bool) (mh : Measurable h)
    (low : Estimates Z.plan (Z.tests F) h (Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h)) :
    let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
    let P := (Z.tests F).sampler
    let B := Lax641446.FormulaSchedule.clip q
    let c := Lax641446.FormulaSchedule.firstSignal q
    let p := Z.calibration.common.hit
    let m := Z.calibration.stages
    ∃ D : Family Z.plan (Z.tests F).M,
      let v := D.project P (clipped D P h B)
      let g := D.project P (D.response P h false)
      m*c*p*ν ≤ ∑ j, stageMoment D P v j ∧
        (∑ j, stageMoment D P (fun i x => v i x-g i x) j) ≤ m*c*p*ν/10 := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let ν := Lax641446.FormulaHistory.variance (Z.tests F) (Z.grid F) h
  let B := Lax641446.FormulaSchedule.clip q
  let C := Lax641446.FormulaSchedule.capture q
  let E := Lax641446.FormulaSchedule.error q
  let T := Lax641446.FormulaSchedule.T q
  let c := Lax641446.FormulaSchedule.firstSignal q
  let η := raw (h:=halves H.history) P.primary
  let μ := Measure.pi η
  let A := Lax641446.GradientEnvelope.kept H P h B
  let ss := Lax641446.FormulaDemand.scales H
  obtain ⟨D,e,_,cap,init,capture,_,coarse,fine⟩ := Lax641446.SharedStages.transfer Z F h mh low
  let f := fun x : Labels (Z.tests F).bits Z.calibration.common.queries H.history => indicator (h (Lax641446.PrimaryScoreCoordinates.score ss e (applyEach (read Lax641446.ScoreCells.Program.eval) x)))
  let u := D.captured P f
  let b₀ := D.response P h false
  let v := D.response P h true
  let w := clipped D P h B
  let l := fun i => Aᶜ.indicator (u i)
  let en := D.energy P
  let V := D.project P w
  let U₀ := D.project P u
  let G := D.project P b₀
  let sub := fun (f g : Index D.test → Labels (Z.tests F).bits Z.calibration.common.queries H.history → ℝ) i x => f i x-g i x
  change en u≤ν at init
  change C*ν≤en U₀ at capture
  change en (sub b₀ u)≤16*E*ν at coarse
  change en (sub b₀ v)≤2*E*ν at fine
  have nn : 0≤ν := (Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => sq_nonneg (u i x)))).trans init
  have params := Lax641446.FormulaSchedule.controls q hq
  have hB₁ : 1≤B := params.2.2.2.2.2.1
  have hB : 0<B := zero_lt_one.trans_le hB₁
  have Bcap : 3200*(T+1)≤B*C := params.2.2.2.2.2.2.1
  obtain ⟨mA,excluded,stable⟩ := Lax641446.GradientEnvelope.cutoff Z F h mh ν low B hB
  have rf : Regular f := Lax641446Proofs.SharedStages.raw_regular P H.history ss e h mh
  have ru i : Regular (u i) := Lax641446Proofs.SharedStages.basic_regular P H.history f rf (D.slot i)
  have rb := Lax641446Proofs.SharedStages.response_regular D P h mh false
  have rv := Lax641446Proofs.SharedStages.response_regular D P h mh true
  have rw' i : Regular (w i) := reg_indicator mA (rv i)
  have rl i : Regular (l i) := reg_indicator mA.compl (ru i)
  have rV i : Regular (V i) := Lax641446Proofs.ScoreMarginals.regular_reveal η _ (rw' i)
  have rU i : Regular (U₀ i) := Lax641446Proofs.ScoreMarginals.regular_reveal η _ (ru i)
  have loss : en l≤C*ν/1600 := by
    apply ((lost D P f rf A mA stable cap).trans excluded).trans
    apply (div_le_iff₀ hB).mpr
    nlinarith only [mul_le_mul_of_nonneg_right Bcap nn]
  have vu : en (sub v u)≤2*en (sub b₀ v)+2*en (sub b₀ u) := by
    apply quadratic D P _ _ _ (fun i => (rv i).sub (ru i)) (fun i => (rb i).sub (rv i)) (fun i => (rb i).sub (ru i))
    intro i x
    nlinarith only [sq_nonneg ((b₀ i x-v i x)+(b₀ i x-u i x))]
  have wu : en (sub w u)≤1*en (sub v u)+1*en l := by
    apply quadratic D P _ _ _ (fun i => (rw' i).sub (ru i)) (fun i => (rv i).sub (ru i)) rl
    intro i x
    change (A.indicator (v i) x-u i x)^2≤1*(v i x-u i x)^2+1*(Aᶜ.indicator (u i) x)^2
    by_cases mem : x∈A
    · simp [mem]
    · simp [mem,sq_nonneg]
  have wc : en (sub w b₀)≤2*en (sub w u)+2*en (sub b₀ u) := by
    apply quadratic D P _ _ _ (fun i => (rw' i).sub (rb i)) (fun i => (rw' i).sub (ru i)) (fun i => (rb i).sub (ru i))
    intro i x
    nlinarith only [sq_nonneg ((w i x-u i x)+(b₀ i x-u i x))]
  have dist₀ : en (sub V U₀)≤en (sub w u) := projection_distance D P w u rw' ru
  have dist : en (sub V G)≤en (sub w b₀) := projection_distance D P w b₀ rw' rb
  have recover : en U₀≤(3/2)*en V+3*en (sub V U₀) := by
    apply quadratic D P _ _ _ rU rV (fun i => (rV i).sub (rU i))
    intro i x
    nlinarith only [sq_nonneg (3*V i x-2*U₀ i x)]
  have scaleE : E*ν=C*ν/160000 := by unfold E C Lax641446.FormulaSchedule.error; ring
  have frac : c=C/4 := rfl
  have hC : 0≤C*ν := mul_nonneg (by dsimp [C,Lax641446.FormulaSchedule.capture]; positivity) nn
  have good : 2*c*ν≤en V := by
    rw [frac]
    linarith only [capture,recover,dist₀,wu,vu,coarse,fine,loss,scaleE,hC]
  have close : en (sub V G)≤c*ν/20 := by
    rw [frac]
    linarith only [dist,wc,wu,vu,coarse,fine,loss,scaleE,hC]
  let m := (Z.calibration.stages:ℝ)
  let p := Z.calibration.common.hit
  have mp : 0≤m*p := mul_nonneg (Nat.cast_nonneg _) Z.calibration.common.hit_pos.le
  refine ⟨D,?_,?_⟩
  · apply le_trans _ (Lax641446.ClippedMoments.scaling D P V).1
    change m*c*p*ν≤m*p/2*en V
    nlinarith only [mul_le_mul_of_nonneg_left good mp]
  · apply (Lax641446.ClippedMoments.scaling D P (sub V G)).2.trans
    change 2*m*p*en (sub V G)≤m*c*p*ν/10
    nlinarith only [mul_le_mul_of_nonneg_left close mp]

end
end Lax641446Proofs.ClippedMoments
