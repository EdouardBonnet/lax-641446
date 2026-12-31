import Lax641446.ForcedProjections
import Lax641446Proofs.PrimaryHistories

namespace Lax641446Proofs.ForcedProjections
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.PrimaryHistories Lax641446.ForcedHistory Lax641446.ScoreCapture
open Lax641446.PrimaryPresentations Lax641446.FormulaCapture Lax641446.FormulaComparisons
open Lax641446.ForcedProjections Lax641446.FiniteWeights Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private instance primaryPr (P : Sampler M k) (js : List Stage) (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by
  rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance

private instance historyPr (P : Sampler M k) (js : List Stage) : IsProbabilityMeasure (Lax641446.FrozenScoreExperiment.law P 0 js) :=
  (Lax641446.FrozenScoreExperiment.bounds P 0 js).1

private instance indexPr (D : Test H M) : IsProbabilityMeasure D.indexLaw := by unfold Test.indexLaw; infer_instance
private instance extraPr (D : Test H M) (P : Sampler M k) : IsProbabilityMeasure (D.extraLaw P) := by unfold Test.extraLaw freshLaw; infer_instance

/--
---
conclusion: Lax641446.ForcedProjections.coupling
---
Reorder the independent primary labels, ordinary history, slot index
and fresh forcing data. Replacing the primaries preserves the ordinary
history law independently of the chosen index. The prescribed forcing
map then gives exactly the comparison law of the rebuilt history.
-/
theorem coupling (D : Test H M) (P : Sampler M k) :
    MeasurePreserving D.draw (((Measure.pi (raw (h:=halves H.history) P.primary)).prod D.indexLaw).prod
      ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P))) (D.forcedLaw P) := by
  let η := Measure.pi (raw (h:=halves H.history) P.primary)
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  have pη : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (raw (h:=halves H.history) P.primary)))
  have pρ : IsProbabilityMeasure ρ := historyPr P H.history
  have reshuffle := Lax641446Proofs.PrimaryHistories.cross η D.indexLaw ρ (D.extraLaw P)
  have ordinary := (Lax641446.PrimaryHistories.coupling P H.history).prod (MeasurePreserving.id (D.indexLaw.prod (D.extraLaw P)))
  have force := (Lax641446.ForcedHistory.distribution H P D.pre D.stage D.post D.split D.pos D.slot D.req).1
  exact force.comp ((measurePreserving_prodAssoc ρ D.indexLaw (D.extraLaw P)).symm.comp (ordinary.comp reshuffle))

theorem noise_range (P : Sampler M k) (j t : ℕ) (g : Score b → Bool) (mg : Measurable g) :
    let f := Lax641446.AdjacentNoise.average (M:=M) H j t g
    Measurable f ∧ ∀ x, 0≤f x ∧ f x≤1 := by
  let η := Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius
  have pi : IsProbabilityMeasure η := (Lax641446.HistoryNoise.support (M:=M) k 0 H.history H.radius
    (fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1)).1
  let v := fun z => indicator (g (Lax641446.AdjacentNoise.score (M:=M) (k:=k) H.history j t z))
  have r : Regular v := Lax641446Proofs.PrimaryHistories.boolean_regular _ (mg.comp (Lax641446Proofs.AdjacentNoise.score_m H P j t))
  have bound z : 0≤v z ∧ v z≤1 := by cases e : g (Lax641446.AdjacentNoise.score (M:=M) (k:=k) H.history j t z) <;> norm_num [v,e,indicator]
  refine ⟨(Lax641446Proofs.PrimaryHistories.regular_average η r).1,fun x => ⟨integral_nonneg (fun y => (bound _).1),?_⟩⟩
  exact (integral_mono ((r.comp (measurable_const (a:=x) |>.prodMk measurable_id)).integrable η)
    (integrable_const (1:ℝ)) (fun y => (bound (x,y)).2)).trans_eq (by simp)

private theorem uniform_sum (D : Test H M) (f : Fin D.count → ℝ) :
    (∑ i, f i)=D.count*∫ i, f i ∂D.indexLaw := by
  rw [Test.indexLaw,Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  simp only [Lax641446.EntropyRounding.mean,Lax641446.FourCalibration.uniform,Fintype.card_fin,←Finset.mul_sum]
  have nz : (D.count:ℝ)≠0 := by exact_mod_cast D.pos.ne'
  field_simp

/--
---
conclusion: Lax641446.ForcedProjections.distance
---
For each distinguished slot project the two conditional lookups onto
its amplitude. Conditional Bessel bounds the squared change by that of
the lookups. Conditional averaging contracts the second moment, and the
squared difference of numbers in the unit interval is bounded by their
absolute difference. Integrate and sum over the uniform slot.
-/
theorem distance (D : Test H M) (P : Sampler M k) (g : Score b → Bool) (mg : Measurable g)
    (U' : Finset (Slot (halves H.history))) (label : Fin D.count → Slot (halves H.history)) :
    let μ := raw (h:=halves H.history) P.primary
    let j := D.pre.length
    let B := fun t i => Lax641446.ScoreAmplitudeBounds.basic μ U' (label i) (D.value P g t i)
    (∑ i, ∫ x, (B j i x-B (j+1) i x)^2 ∂Measure.pi μ) ≤
      D.count*(∫ x, |Lax641446.AdjacentNoise.average H j j g x-Lax641446.AdjacentNoise.average H j (j+1) g x| ∂D.forcedLaw P) := by
  let j := D.pre.length
  let μ := raw (h:=halves H.history) P.primary
  let η := Measure.pi μ
  let ρ := (Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P)
  let θ := η.prod D.indexLaw
  have pη : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi (raw (h:=halves H.history) P.primary)))
  have pρ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.FrozenScoreExperiment.law P 0 H.history).prod (D.extraLaw P)))
  have pθ : IsProbabilityMeasure θ := inferInstanceAs (IsProbabilityMeasure (η.prod D.indexLaw))
  let a := fun t => Lax641446.AdjacentNoise.average (M:=M) H j t g
  have ma (t : ℕ) := noise_range (H:=H) P j t g mg
  have ra (t : ℕ) : Regular (a t) := ⟨(ma t).1,1,fun x => (abs_of_nonneg ((ma t).2 x).1).le.trans ((ma t).2 x).2⟩
  let f := fun t => (a t) ∘ D.draw
  have mp := Lax641446.ForcedProjections.coupling D P
  have rf (t : ℕ) : Regular (f t) := (ra t).comp mp.measurable
  let av := fun t z => ∫ y, f t (z,y) ∂ρ
  have rav (t : ℕ) : Regular (av t) := Lax641446Proofs.PrimaryHistories.regular_average ρ (rf t)
  let d := fun z => f j z-f (j+1) z
  let v := fun z => av j z-av (j+1) z
  have rd : Regular d := (rf j).sub (rf (j+1))
  have rv : Regular v := (rav j).sub (rav (j+1))
  have absd : Regular (fun z => |d z|) := ⟨continuous_abs.measurable.comp rd.1,rd.2.choose,fun z => (abs_abs _).le.trans (rd.2.choose_spec z)⟩
  have sq (z) : (d z)^2≤|d z| := by
    have h := (ma j).2 (D.draw z)
    have k := (ma (j+1)).2 (D.draw z)
    change 0≤a j (D.draw z) ∧ a j (D.draw z)≤1 at h
    change 0≤a (j+1) (D.draw z) ∧ a (j+1) (D.draw z)≤1 at k
    have hl : |d z|≤1 := abs_le.mpr (by change -1≤a j (D.draw z)-a (j+1) (D.draw z) ∧ a j (D.draw z)-a (j+1) (D.draw z)≤1; constructor <;> linarith)
    rw [←sq_abs]
    simpa [pow_two] using mul_le_mul_of_nonneg_left hl (abs_nonneg (d z))
  have moments : (∫ z, (v z)^2 ∂θ)≤∫ z, |d z| ∂θ.prod ρ := by
    have it := absd.integrable (θ.prod ρ)
    rw [integral_prod _ it]
    apply integral_mono (rv.sq.integrable θ) it.integral_prod_left
    intro z
    have rm (t : ℕ) : Regular (fun y => f t (z,y)) := (rf t).comp (measurable_const.prodMk measurable_id)
    have eq : v z=∫ y, d (z,y) ∂ρ := (integral_sub ((rm j).integrable ρ) ((rm (j+1)).integrable ρ)).symm
    change (v z)^2≤∫ y, |d (z,y)| ∂ρ
    rw [eq]
    exact (Lax641446Proofs.PrimaryHistories.square_average ρ ((rm j).sub (rm (j+1)))).trans
      (integral_mono (((rm j).sub (rm (j+1))).sq.integrable ρ) ((absd.comp (measurable_const.prodMk measurable_id)).integrable ρ) (fun y => sq (z,y)))
  have re (t) (i : Fin D.count) : Regular (D.value P g t i) := (rav t).comp (measurable_id.prodMk measurable_const)
  have part (i : Fin D.count) := Lax641446.ScoreAmplitudeBounds.perturbation μ U' {label i} (D.value P g j i) (D.value P g (j+1) i)
    (re j i).1 (re (j+1) i).1 (re j i).2.choose (re (j+1) i).2.choose (re j i).2.choose_spec (re (j+1) i).2.choose_spec
  dsimp only
  calc
    _ ≤ ∑ i : Fin D.count, ∫ x, (v (x,i))^2 ∂η := by
      apply Finset.sum_le_sum
      intro i _
      have h := part i
      simp only [Finset.sum_singleton] at h
      exact h
    _ = D.count*(∫ z, (v z)^2 ∂θ) := by
      rw [uniform_sum D,integral_prod_symm _ (rv.sq.integrable θ)]
    _ ≤ D.count*∫ z, |d z| ∂θ.prod ρ := mul_le_mul_of_nonneg_left moments (Nat.cast_nonneg _)
    _ = _ := congrArg (fun c : ℝ => D.count*c) (Lax641446Proofs.PrimaryPresentations.pushed mp _
      (continuous_abs.measurable.comp ((ra j).sub (ra (j+1))).1))

/--
---
conclusion: Lax641446.ForcedProjections.shared_stage
---
Use the shared form of the actual stage comparison. Its uniform index
ranges over half the full slots. The scale funding bounds this count
times the squared scale and hit probability by twice the reciprocal
stage count. Multiplying by the comparison allowance pays for all the
coarse-to-fine projection errors at the stage.
-/
theorem shared_stage {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (hn : 0≤ν) (low : Estimates Z.plan (Z.tests F) g ν) (j : Fin Z.calibration.stages) :
    let pre := (before Z.plan j).map live
    let s := live (choice Z.plan j)
    let post := (afterStage Z.plan j).map live
    ∃ (eq : Z.plan.history=pre++s::post) (pos : 0<s.count),
      let D : Test Z.plan (Z.tests F).M := ⟨pre,s,post,eq,s.count,pos,id,none⟩
      let P := (Z.tests F).sampler
      let μ := raw (h:=halves Z.plan.history) P.primary
      ∀ (U' : Finset (Slot (halves Z.plan.history))) (label : Fin s.count → Slot (halves Z.plan.history)),
        let B := fun t i => Lax641446.ScoreAmplitudeBounds.basic μ U' (label i) (D.value P g t i)
        (∑ i, ∫ x, (B pre.length i x-B (pre.length+1) i x)^2 ∂Measure.pi μ) ≤ 2*Lax641446.FormulaSchedule.error q*ν/Z.calibration.stages := by
  let H := Z.plan
  let P := (Z.tests F).sampler
  let par := Z.calibration.funding hq
  let S := choice H j
  let b := before H j
  let pre := b.map live
  let post := (afterStage H j).map live
  let s := live S
  have split : H.choices.reverse=b++S::afterStage H j := by
    simp only [b,S,before,afterStage,choice,List.getElem_cons_drop,List.take_append_drop]
  have funded := Lax641446.FundedHistory.at_stage H b S (afterStage H j) split
  have chosen := low.stage j (some (.inr none))
  obtain ⟨eq,pos,size,cap⟩ := chosen
  refine ⟨eq,pos,?_⟩
  dsimp only
  intro U' label
  let D : Test H (Z.tests F).M := ⟨pre,s,post,eq,s.count,pos,id,none⟩
  have hcost : (∫ x, |Lax641446.AdjacentNoise.average H pre.length pre.length g x-
      Lax641446.AdjacentNoise.average H pre.length (pre.length+1) g x| ∂D.forcedLaw P)≤par.e*par.p*(S.scale:ℝ)^2*ν := by
    let cost (t : ℕ) := ∫ x, |Lax641446.AdjacentNoise.average H t t g x-Lax641446.AdjacentNoise.average H t (t+1) g x| ∂D.forcedLaw P
    have cb : cost b.length≤par.e*par.p*(S.scale:ℝ)^2*ν := cap
    exact (congrArg (fun n => cost n≤par.e*par.p*(S.scale:ℝ)^2*ν) (show pre.length=b.length from List.length_map live)).mpr cb
  have half : 2*(s.count:ℝ)≤(S.slots:ℝ) := by
    exact_mod_cast (show 2*(S.slots/2)≤S.slots by omega)
  let u := par.p*(S.scale:ℝ)^2*(par.stages:ℝ)
  have hu : 0≤u := mul_nonneg (mul_nonneg par.p_pos.le (sq_nonneg _)) (Nat.cast_nonneg _)
  have bound := (mul_le_mul_of_nonneg_left half hu).trans funded.scale_upper
  have scale : u*s.count≤2 := by linarith only [show u*(2*s.count)≤4 from bound]
  have stages : (0:ℝ)<par.stages := by exact_mod_cast par.stages_pos
  exact (Lax641446.ForcedProjections.distance D P g mg U' label).trans ((mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D.count)).trans (show
      (s.count:ℝ)*(par.e*par.p*(S.scale:ℝ)^2*ν)≤2*par.e*ν/par.stages from by
    rw [le_div_iff₀ stages]
    calc
      _ = (u*s.count)*(par.e*ν) := by dsimp only [u]; ring
      _ ≤ 2*(par.e*ν) := mul_le_mul_of_nonneg_right scale (mul_nonneg par.e_pos.le hn)
      _ = _ := by ring))


end
end Lax641446Proofs.ForcedProjections
