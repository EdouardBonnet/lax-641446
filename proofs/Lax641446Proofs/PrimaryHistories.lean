import Lax641446.PrimaryHistories
import Lax641446Proofs.FrozenCapture
import Lax641446Proofs.PresentedForcing

namespace Lax641446Proofs.PrimaryHistories
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreCapture Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.PresentedTrials Lax641446.PrimaryPresentations
open Lax641446.ExteriorSelection Lax641446.FormulaCapture Lax641446.FiniteWeights
open Lax641446.PrimaryScoreCoordinates Lax641446.FormulaComparisons Lax641446.PrimaryHistories
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b}

def headTail (s : Stage) (js : List Stage) : Fin s.count ⊕ HalfSlot js ≃ HalfSlot (s::js) where
  toFun
    | .inl i => ⟨0,i⟩
    | .inr ⟨j,i⟩ => ⟨j.succ,i⟩
  invFun i := Fin.cases (motive:= fun j => Fin (halves (s::js) j) → Fin s.count ⊕ HalfSlot js)
    Sum.inl (fun j i => .inr ⟨j,i⟩) i.1 i.2
  left_inv := by rintro (i|⟨j,i⟩) <;> rfl
  right_inv := by
    rintro ⟨j,i⟩
    revert i
    refine Fin.cases ?_ (fun j => ?_) j <;> intro i <;> rfl

private def flag (ι : Type) : ι ⊕ ι ≃ ι × Bool where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun := fun (i,d) => if d then .inr i else .inl i
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,d⟩; cases d <;> rfl

theorem cross {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (η : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] :
    MeasurePreserving (fun z : (A × B) × C × D => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (ρ.prod η)) ((μ.prod ρ).prod (ν.prod η)) := by
  have swap := (Measure.measurePreserving_swap (μ:=ν) (ν:=ρ)).prod (MeasurePreserving.id η)
  have inner := (measurePreserving_prodAssoc ρ ν η).comp (swap.comp (measurePreserving_prodAssoc ν ρ η).symm)
  exact (measurePreserving_prodAssoc μ ρ (ν.prod η)).symm.comp (((MeasurePreserving.id μ).prod inner).comp (measurePreserving_prodAssoc μ ν (ρ.prod η)))

private theorem groups {A I J I' : Type} [MeasurableSpace A] [Fintype I] [Fintype J] [Fintype I']
    (μ : Measure A) [IsProbabilityMeasure μ] (e : I ⊕ J ≃ I') :
    MeasurePreserving (fun x : I' → A => (fun i => x (e (.inl i)),fun j => x (e (.inr j))))
      (Measure.pi fun _ : I' => μ) ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : J => μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ => μ)).comp (measurePreserving_piCongrLeft (fun _ => μ) e).symm

theorem pairLabels (P : Sampler M k) (js : List Stage) :
    MeasurePreserving (fun x : Labels b k js => fun i : Slot (halves js) => (x (i,false),x (i,true)))
      (Measure.pi (raw (h:=halves js) P.primary)) (Measure.pi fun _ => (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude) := by
  let I := Slot (halves js)
  let η := raw (h:=halves js) P.primary
  have p (c : Coord (halves js)) : IsProbabilityMeasure (η c) := by rcases c with ⟨i,d⟩; cases d <;> dsimp only [η,raw,field] <;> infer_instance
  have part := (measurePreserving_piCongrLeft η (flag I)).symm
  have halves := measurePreserving_sumPiEquivProdPi (fun i : I ⊕ I => η (flag I i))
  exact (Lax641446.ResamplingLaw.product (fun _ : I => (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure) (fun _ => Lax641446.PrimaryScoreLaw.amplitude)).comp (halves.comp part)

private theorem replace (P : Sampler M k) (l : ℕ) (js : List Stage) :
    let μ := (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude
    MeasurePreserving (Function.uncurry (withPrimary (M:=M) l js))
      ((Measure.pi fun _ : HalfSlot js => μ).prod (worldLaw P l js)) (worldLaw P l js) := by
  let μ := (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude
  have pm : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude))
  induction js generalizing l with
  | nil =>
    have := Lax641446.ScoreHistory.probability P l []
    exact measurePreserving_snd (μ:=Measure.pi fun _ : HalfSlot [] => μ) (ν:=worldLaw P l [])
  | cons s js ih =>
    let l' := nextSize k l s
    let τ := trialLaw P (2^l) s.rate s.lower s.upper
    let B := batchLaw P l s
    let T := worldLaw P l' js
    let head := Measure.pi (fun _ : Fin s.count => μ)
    let tail := Measure.pi (fun _ : HalfSlot js => μ)
    have pt : IsProbabilityMeasure T := Lax641446.ScoreHistory.probability P l' js
    have ps := (Lax641446.PresentedTrials.distribution P (2^l) s.rate s.lower s.upper).1
    have pb : IsProbabilityMeasure B := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin s.count => sampleLaw P (2^l) s.rate s.lower s.upper))
    have ph : IsProbabilityMeasure head := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin s.count => μ))
    have pl : IsProbabilityMeasure tail := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : HalfSlot js => μ))
    have pt' : IsProbabilityMeasure τ := Lax641446Proofs.PresentedForcing.trialPr P (2^l) s.rate s.lower s.upper
    have one := (MeasurePreserving.id μ).prod (measurePreserving_snd (μ:=μ) (ν:=τ))
    have pair := Lax641446.ResamplingLaw.product (fun _ : Fin s.count => μ) (fun _ => sampleLaw P (2^l) s.rate s.lower s.upper)
    have stage := (measurePreserving_pi _ _ (fun _ : Fin s.count => one)).comp pair
    have regroup := (groups μ (headTail s js)).prod (MeasurePreserving.id (B.prod T))
    exact (stage.prod (ih l')).comp ((cross head tail B T).comp regroup)

/--
---
conclusion: Lax641446.PrimaryHistories.coupling
---
Pair each labelled program with its amplitude, split the coordinates into
the two prescribed halves, and replace the primary entries of independent
histories. Each new primary is independent of the retained conditional
trial. Independence over all slots and stages gives the original joint law.
-/
theorem coupling (P : Sampler M k) (js : List Stage) :
    MeasurePreserving (Function.uncurry (rebuild (M:=M) js))
      ((Measure.pi (raw (h:=halves js) P.primary)).prod (Lax641446.FrozenScoreExperiment.law P 0 js))
      (Lax641446.FrozenScoreExperiment.law P 0 js) := by
  let μ := (Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude
  let ν := Measure.pi (fun _ : HalfSlot js => μ)
  let ρ := worldLaw P 0 js
  have pm : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((Lax641446.PrimaryScoreLaw.pmf P.primary).toMeasure.prod Lax641446.PrimaryScoreLaw.amplitude))
  have pn : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : HalfSlot js => μ))
  have pr : IsProbabilityMeasure ρ := Lax641446.ScoreHistory.probability P 0 js
  have pp (c : Coord (halves js)) : IsProbabilityMeasure (raw P.primary c) := by rcases c with ⟨i,d⟩; cases d <;> dsimp only [raw,field] <;> infer_instance
  have both := ((groups μ (halvesEquiv (halves js))).comp (pairLabels P js)).prod (MeasurePreserving.id (ρ.prod ρ))
  exact ((replace P 0 js).prod (replace P 0 js)).comp ((cross ν ν ρ ρ).comp both)

theorem halfStart (l : ℕ) (js : List Stage) (z : HalfSlot js → Program b k × ℝ)
    (x : World M k l js) (w : Assignment b) :
    start l js (withPrimary l js z x) w =
      ∑ i : HalfSlot js, (js.get i.1).scale*(z i).2*indicator ((z i).1.eval w) := by
  induction js generalizing l with
  | nil =>
    let empty : IsEmpty (HalfSlot []) := ⟨fun s => Fin.elim0 s.1⟩
    simp [start]
  | cons s js ih =>
    let v := fun i : HalfSlot (s::js) => ((s::js).get i.1).scale*(z i).2*indicator ((z i).1.eval w)
    rw [←show (∑ i : Fin s.count ⊕ HalfSlot js, v (headTail s js i))=∑ i, v i from (headTail s js).sum_comp v,Fintype.sum_sum_type]
    change s.scale*(∑ i : Fin s.count, _)+start _ js (withPrimary _ js _ x.2) w= _+_
    rw [ih,Finset.mul_sum]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro i _
      exact (mul_assoc _ _ _).symm
    · rfl

/--
---
conclusion: Lax641446.PrimaryHistories.initial
---
Each initial half is the sum of its original labelled entries at their
stage scales. Reindex the two sums by the full slot set. Reading the
programs as predicates gives exactly the primary score for every assignment.
-/
theorem initial (js : List Stage) (ss : List ℝ) (e : Slot (halves js) ≃ Fin ss.length)
    (same : ∀ i, ss.get (e i)=(js.get i.1).scale) (x : Labels b k js)
    (y : Lax641446.FrozenScoreExperiment.Sample M k 0 js) :
    Lax641446.FrozenScoreExperiment.score Fin.elim0 js 0 (rebuild js x y) =
      score ss e (applyEach (read Program.eval) x) := by
  funext w
  let v := fun i : Slot (halves js) => (js.get i.1).scale*x (i,true)*indicator ((x (i,false)).eval w)
  have zero (s : List Stage) {l : ℕ} (old : Lax641446.ScoreKeys.Names b l) (u : World M k l s) : after old s 0 u=start l s u := by cases s <;> rfl
  simp only [Lax641446.FrozenScoreExperiment.score,zero,Pi.add_apply,rebuild,halfStart]
  rw [Lax641446Proofs.FrozenCapture.score_sum]
  simp only [same]
  change _=∑ i, v i
  rw [←(halvesEquiv (halves js)).sum_comp v,Fintype.sum_sum_type]
  rfl

open Lax641446Proofs.ScoreErasureProduct

theorem regular_average {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure Y) [IsProbabilityMeasure η] {f : X × Y → ℝ} (r : Regular f) : Regular (fun x => ∫ y, f (x,y) ∂η) := by
  obtain ⟨mf,C,cap⟩ := r
  refine ⟨mf.stronglyMeasurable.integral_prod_right'.measurable,C,fun x => ?_⟩
  exact (norm_integral_le_of_norm_le_const (μ:=η) (f:=fun y => f (x,y)) (C:=C)
    (Filter.Eventually.of_forall (fun y => cap (x,y)))).trans (by simp)

theorem boolean_regular {X : Type} [MeasurableSpace X] (f : X → Bool) (mf : Measurable f) :
    Regular (fun x => indicator (f x)) :=
  ⟨(measurable_of_finite indicator).comp mf,1,fun x => by cases h : f x <;> simp [indicator,h]⟩

private theorem smoothed_regular {U : Lax641446.ScoreFunding.Parameters} (H : Lax641446.FundedHistory.Plan U k)
    (P : Sampler M k) (j : ℕ) (g : Score b → Bool) (mg : Measurable g) : Regular (Lax641446.CumulativeComparison.smoothed H j (M:=M) g) := by
  let η := Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius
  have n : IsProbabilityMeasure η := (Lax641446.HistoryNoise.support (M:=M) k 0 H.history H.radius
    (fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1)).1
  exact regular_average η (boolean_regular _ (mg.comp (Lax641446Proofs.CumulativeComparison.measurable_pair H P j true)))

private theorem labelled_regular (P : Sampler M k) (js : List Stage) (ss : List ℝ)
    (e : Slot (halves js) ≃ Fin ss.length) (g : Score b → Bool) (mg : Measurable g) :
    Regular (fun x : Labels b k js => indicator (g (score ss e (applyEach (read Program.eval) x)))) := by
  have m : Measurable (applyEach (read (h:=halves js) (Program.eval (b:=b) (k:=k)))) := measurable_pi_lambda _ fun c =>
    (Lax641446Proofs.PrimaryPresentations.laws P.primary Program.eval c).measurable.comp (measurable_pi_apply c)
  exact boolean_regular _ (mg.comp ((Lax641446Proofs.PrimaryScoreCoordinates.score_m ss e).comp m))

theorem square_average {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {d : X → ℝ} (r : Regular d) : (∫ x, d x ∂μ)^2≤∫ x, (d x)^2 ∂μ := by
  obtain ⟨md,C,cap⟩ := r
  have lp : MemLp d 2 μ := .of_bound md.aestronglyMeasurable C (Filter.Eventually.of_forall cap)
  have pos := ProbabilityTheory.variance_nonneg d μ
  rw [ProbabilityTheory.variance_eq_sub lp] at pos
  exact sub_nonneg.mp pos

/--
---
conclusion: Lax641446.PrimaryHistories.approximation
---
Condition the rebuilt history on its primary labels. Its initial lookup
is then fixed. The square of the resulting mean error is bounded by its
conditional second moment. Integrating restores the original joint law,
where the cumulative comparison already bounds this second moment.
-/
theorem approximation {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (low : Estimates Z.plan (Z.tests F) g ν)
    (e : Slot (halves Z.plan.history) ≃ Fin (Lax641446.FormulaDemand.scales Z.plan).length)
    (same : ∀ i, (Lax641446.FormulaDemand.scales Z.plan).get (e i)=(Z.plan.history.get i.1).scale)
    (j : Fin Z.calibration.stages) :
    let μ := raw (h:=halves Z.plan.history) (Z.tests F).sampler.primary
    let f := fun x => indicator (g (score (Lax641446.FormulaDemand.scales Z.plan) e (applyEach (read Program.eval) x)))
    (∫ x, (f x-averaged Z.plan (Z.tests F).sampler j g x)^2 ∂Measure.pi μ) ≤ Lax641446.FormulaSchedule.error q*ν/Z.calibration.stages := by
  let H := Z.plan
  let E := Z.tests F
  let P := E.sampler
  let js := H.history
  let μ := raw (h:=halves js) P.primary
  let η := Measure.pi μ
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 js
  have p (c : Coord (halves js)) : IsProbabilityMeasure (μ c) := by rcases c with ⟨i,d⟩; cases d <;> dsimp only [μ,raw,field] <;> infer_instance
  have pη : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (Measure.pi μ))
  have pρ : IsProbabilityMeasure ρ := (Lax641446.FrozenScoreExperiment.bounds P 0 js).1
  let ss := Lax641446.FormulaDemand.scales H
  let f := fun x : Labels E.bits Z.calibration.common.queries js => indicator (g (score ss e (applyEach (read Program.eval) x)))
  let a := fun x => indicator (g (Lax641446.FrozenScoreExperiment.score (M:=E.M) (k:=Z.calibration.common.queries) Fin.elim0 js 0 x))
  let sm := Lax641446.CumulativeComparison.smoothed (M:=E.M) H j g
  let op := Function.uncurry (rebuild (M:=E.M) (k:=Z.calibration.common.queries) js)
  have mp := Lax641446.PrimaryHistories.coupling P js
  have rf : Regular f := labelled_regular P js ss e g mg
  have ra : Regular a := boolean_regular _ (mg.comp (Lax641446.FrozenScoreExperiment.demand P Fin.elim0 js).measurable)
  have rsm : Regular sm := smoothed_regular H P j g mg
  have rav : Regular (averaged H P j g) := regular_average ρ (rsm.comp mp.measurable)
  let d := fun z => f z.1 - sm (op z)
  have rd : Regular d := (rf.comp measurable_fst).sub (rsm.comp mp.measurable)
  have eq (x : Labels E.bits Z.calibration.common.queries js) :
      (∫ y, d (x,y) ∂ρ)=f x-averaged H P j g x := by
    let r := (rsm.comp mp.measurable).comp (measurable_const (a:=x) |>.prodMk measurable_id)
    change (∫ y, f x-sm (op (x,y)) ∂ρ)=_
    have it : Integrable (fun y => sm (op (x,y))) ρ := r.integrable ρ
    rw [integral_sub (integrable_const (f x)) it,integral_const,probReal_univ,one_smul]
    rfl
  have match_initial (z) : a (op z)=f z.1 :=
    congrArg (fun v => indicator (g v)) (Lax641446.PrimaryHistories.initial js ss e same z.1 z.2)
  change (∫ x, (f x-averaged H P j g x)^2 ∂η)≤_
  calc
    _ ≤ ∫ z, (d z)^2 ∂η.prod ρ := by
      have integrable := rd.sq.integrable (η.prod ρ)
      rw [integral_prod _ integrable]
      apply integral_mono ((rf.sub rav).sq.integrable η) integrable.integral_prod_left
      intro x
      change (f x-averaged H P j g x)^2≤∫ y, (d (x,y))^2 ∂ρ
      rw [←eq x]
      exact square_average ρ (rd.comp (measurable_const.prodMk measurable_id))
    _ = ∫ y, (a y-sm y)^2 ∂ρ := by
      have push := Lax641446Proofs.PrimaryPresentations.pushed mp _ (ra.sub rsm).sq.1
      change (∫ z, (a (op z)-sm (op z))^2 ∂η.prod ρ)=_ at push
      simpa only [d,match_initial] using push
    _ ≤ _ := low.primary.histories j

/--
---
conclusion: Lax641446.PrimaryHistories.projection_error
---
For each stage apply conditional Bessel to the difference of the
initial and updated lookups, on any chosen collection of slots. Each
stage costs at most its share of the cumulative error. Summing over
all stages gives the stated budget on the unnormalized increments.
-/
theorem projection_error {q : ℕ} {hq : 0<q} {mix : ℝ} (Z : Construction q hq mix)
    (F : Lax641446.GapReduction.Formula) (g : Score (Z.tests F).bits → Bool) (mg : Measurable g)
    (ν : ℝ) (low : Estimates Z.plan (Z.tests F) g ν)
    (e : Slot (halves Z.plan.history) ≃ Fin (Lax641446.FormulaDemand.scales Z.plan).length)
    (same : ∀ i, (Lax641446.FormulaDemand.scales Z.plan).get (e i)=(Z.plan.history.get i.1).scale)
    (U : Finset (Slot (halves Z.plan.history))) (S : Fin Z.calibration.stages → Finset (Slot (halves Z.plan.history))) :
    let μ := raw (h:=halves Z.plan.history) (Z.tests F).sampler.primary
    let f := fun x => indicator (g (score (Lax641446.FormulaDemand.scales Z.plan) e (applyEach (read Program.eval) x)))
    let d := fun (j : Fin Z.calibration.stages) i x => Lax641446.ScoreAmplitudeBounds.basic μ U i f x -
      Lax641446.ScoreAmplitudeBounds.basic μ U i (averaged Z.plan (Z.tests F).sampler j g) x
    (∑ j : Fin Z.calibration.stages, ∑ i ∈ S j, ∫ x, (d j i x)^2 ∂Measure.pi μ) ≤ Lax641446.FormulaSchedule.error q*ν := by
  let P := (Z.tests F).sampler
  let H := Z.plan
  let μ := raw (h:=halves H.history) P.primary
  have p (c : Coord (halves H.history)) : IsProbabilityMeasure (μ c) := by rcases c with ⟨i,d⟩; cases d <;> dsimp only [μ,raw,field] <;> infer_instance
  let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
  have pr : IsProbabilityMeasure ρ := (Lax641446.FrozenScoreExperiment.bounds P 0 H.history).1
  dsimp only
  apply le_trans (Finset.sum_le_sum (g:=fun _ => Lax641446.FormulaSchedule.error q*ν/Z.calibration.stages) (fun j _ => ?_))
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have pos : (Z.calibration.stages : ℝ) ≠ 0 := by exact_mod_cast Z.calibration.stages_pos.ne'
    field_simp
    rfl
  · obtain ⟨mf,C,cap⟩ := labelled_regular P H.history _ e g mg
    obtain ⟨ma,D,bd⟩ := regular_average ρ ((smoothed_regular H P j g mg).comp (Lax641446.PrimaryHistories.coupling P H.history).measurable)
    exact (Lax641446.ScoreAmplitudeBounds.perturbation μ U (S j) _ _ mf ma C D cap bd).trans (Lax641446.PrimaryHistories.approximation Z F g mg ν low e same j)

end
end Lax641446Proofs.PrimaryHistories
