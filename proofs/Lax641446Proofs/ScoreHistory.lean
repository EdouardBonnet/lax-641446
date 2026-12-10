import Lax641446.ScoreHistory
import Lax641446Proofs.PresentedTrials

namespace Lax641446Proofs.ScoreHistory
open MeasureTheory Filter Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores
open Lax641446.PrimitivePrograms Lax641446.PresentedTrials Lax641446.ExteriorSelection
open Lax641446.FiniteWeights Lax641446.ScoreHistory Lax641446.WidthThreshold
open scoped Classical ENNReal
noncomputable section
variable {b k : ℕ} {M : Tests b}

private instance batch_probability (P : Sampler M k) (l : ℕ) (j : Stage) : IsProbabilityMeasure (batchLaw P l j) := by
  have := (Lax641446Proofs.PresentedTrials.distribution P (2^l) j.rate j.lower j.upper).1
  unfold batchLaw; infer_instance

/--
---
conclusion: Lax641446.ScoreHistory.probability
---
Every presented trial is a probability measure. The finite independent
batch and the recursive product with all later batches therefore have
mass one.
-/
theorem probability (P : Sampler M k) (l : ℕ) (js : List Stage) : IsProbabilityMeasure (worldLaw P l js) := by
  induction js generalizing l with
  | nil => change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  | cons j js ih =>
    have := ih (nextSize k l j)
    change IsProbabilityMeasure ((batchLaw P l j).prod (worldLaw P (nextSize k l j) js))
    infer_instance

open Lax641446.PrimaryScoreLaw

private def addPrimary {n : ℕ} (s : ℝ) (z : (Fin n → Predicate b × ℝ) × Score b) : Score b :=
  fun w => z.2 w + s*∑ i, (z.1 i).2*indicator ((z.1 i).1 w)

private theorem repeated (Q : Law (Predicate b)) (ss : List ℝ) (s : ℝ) (n : ℕ) :
    let μ := (pmf Q).toMeasure.prod amplitude
    MeasurePreserving (addPrimary (n := n) s) ((Measure.pi (fun _ : Fin n => μ)).prod (demand Q ss))
      (demand Q (List.replicate n s ++ ss)) := by
  let μ := (pmf Q).toMeasure.prod amplitude
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((pmf Q).toMeasure.prod amplitude))
  have hss := (Lax641446Proofs.PrimaryScoreLaw.probability Q ss).1
  induction n with
  | zero =>
    have h : addPrimary (b := b) (n := 0) s = Prod.snd := by funext z w; simp [addPrimary]
    simpa only [h,List.replicate_zero,List.nil_append] using
      (measurePreserving_snd (μ := Measure.pi (fun _ : Fin 0 => μ)) (ν := demand Q ss))
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin n => μ)
    have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
    have split := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).prod (MeasurePreserving.id (demand Q ss))
    have assoc := (measurePreserving_prodAssoc μ ν (demand Q ss)).comp split
    have tail := (MeasurePreserving.id μ).prod ih
    have single := (Lax641446Proofs.PrimaryScoreLaw.update_measurable (b := b) s).measurePreserving
      (μ.prod (demand Q (List.replicate n s ++ ss)))
    rw [List.replicate_succ,List.cons_append]
    convert single.comp (tail.comp assoc) using 1 <;> try rfl
    funext z w
    change z.2 w+s*∑ i, (z.1 i).2*indicator ((z.1 i).1 w) =
      (z.2 w+s*∑ i : Fin n, (z.1 (Fin.succAbove 0 i)).2*indicator ((z.1 (Fin.succAbove 0 i)).1 w)) + s*(z.1 0).2*indicator ((z.1 0).1 w)
    rw [Fin.sum_univ_succ]
    simp only [Fin.zero_succAbove]
    ring

/--
---
conclusion: Lax641446.ScoreHistory.demand_marginal
---
Project each presented trial to its primary predicate and amplitude.
These coordinates have the independent one-slot law in every batch.
Split off each coordinate and add its primary contribution, recovering
the recursive demand measure with the original scales in order.
-/
theorem demand_marginal (P : Sampler M k) (l : ℕ) (js : List Stage) :
    MeasurePreserving (start (M := M) (k := k) l js) (worldLaw P l js) (demand (vertical M none) (weights js)) := by
  induction js generalizing l with
  | nil =>
    exact ⟨measurable_const,Measure.map_dirac' measurable_const ()⟩
  | cons j js ih =>
    let Q := vertical M none
    let μ := (pmf Q).toMeasure.prod amplitude
    let f (x : Sample M k (2^l)) := (x.1.1.eval,x.1.2)
    have smp := Lax641446Proofs.PresentedTrials.distribution P (2^l) j.rate j.lower j.upper
    have samplePr := smp.1
    have st := smp.2
    have restPr := probability P (nextSize k l j) js
    have pr := (Lax641446Proofs.ScorePathMenu.distribution M (2^l) j.rate j.lower j.upper).1
    have one : MeasurePreserving f (sampleLaw P (2^l) j.rate j.lower j.upper) μ :=
      (measurePreserving_fst (μ := μ) (ν := Lax641446.ScorePathMenu.trial M (2^l) j.rate j.lower j.upper)).comp st
    have batch := measurePreserving_pi _ _ (fun _ : Fin j.count => one)
    have tail := ih (nextSize k l j)
    have product := batch.prod tail
    have res := (repeated Q (weights js) j.scale j.count).comp product
    let tailScore := start (M := M) (k := k) (nextSize k l j) js
    have eq : (fun z : Batch M k l j × World M k (nextSize k l j) js => primary j z.1 + tailScore z.2) =
        addPrimary j.scale ∘ Prod.map (fun x i => f (x i)) tailScore := by
      funext z w
      exact add_comm _ _
    change MeasurePreserving (fun z : Batch M k l j × World M k (nextSize k l j) js => primary j z.1 + tailScore z.2) _ _
    rw [eq]
    exact res

local instance namesSpace (b k : ℕ) : MeasurableSpace (Names b k) := ⊤
local instance namesDiscrete (b k : ℕ) : DiscreteMeasurableSpace (Names b k) := ⟨fun _ => trivial⟩

private theorem names_m {l : ℕ} (old : Names b l) (j : Stage) : Measurable (nextNames (M := M) (k := k) old (j := j)) := by
  let code (x : Batch M k l j) (i : Fin j.count) := ((x i).1.1,(x i).2.1,(x i).2.2.1)
  have m : Measurable code := by
    apply measurable_pi_lambda
    intro i
    exact ((measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).comp (measurable_pi_apply i)
  let f (z : Fin j.count → Program b k × Option (Lax641446.ScorePathMenu.Tag M (2^l)) × (Program b k × Program b k)) :=
    refine old (fun i => ⟨(z i).1,(z i).2.1.map (fun _ => (z i).2.2)⟩)
  exact (measurable_of_finite f).comp m

private theorem one {l : ℕ} (P : Sampler M k) (old : Names b l) (j : Stage) (w : Assignment b)
    (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m) (hs : j.count*j.scale^2*p*m ≤ 4) :
    let d := fun x : Batch M k l j => actual old j x w-primary j x w
    Measurable d ∧ Integrable d (batchLaw P l j) ∧ (∫ x, |d x| ∂batchLaw P l j) ≤ allocation p m j := by
  let η := Lax641446.ScoreReplacementCost.law M (vertical M none) (2^l) j.rate j.lower j.upper
  let f := Lax641446.ScoreReplacementCost.displacement M (n := j.count) (cell old) w j.scale
  have single := Lax641446Proofs.PresentedTrials.distribution P (2^l) j.rate j.lower j.upper
  have sem := (Lax641446Proofs.ScorePathMenu.distribution M (2^l) j.rate j.lower j.upper).1
  have prob : IsProbabilityMeasure η := by unfold η Lax641446.ScoreReplacementCost.law; infer_instance
  let mapBatch (x : Batch M k l j) (i : Fin j.count) := decode (x i)
  have pushed : MeasurePreserving mapBatch (batchLaw P l j) (Measure.pi fun _ : Fin j.count => η) :=
    measurePreserving_pi _ _ (fun _ => single.2)
  have md := Lax641446Proofs.ScoreReplacementCost.difference_m M (cell old) w
  have mf : Measurable f := measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => md.comp (measurable_pi_apply i))
  have eq (x : Batch M k l j) : actual old j x w-primary j x w = f (mapBatch x) := by
    simp only [actual,primary,f,Lax641446.ScoreReplacementCost.displacement,←mul_sub,←Finset.sum_sub_distrib]
    rfl
  have integ := ((Lax641446Proofs.ScoreReplacementCost.slot M (vertical M none) (2^l) j.rate j.lower j.upper (cell old) w).1.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2))
  have if' : Integrable f (Measure.pi fun _ : Fin j.count => η) := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _
    exact (measurePreserving_eval (fun _ : Fin j.count => η) i).integrable_comp_of_integrable integ
  refine ⟨by simpa only [funext eq,Function.comp_def] using mf.comp pushed.measurable,?_,?_⟩
  · simpa only [funext eq,Function.comp_def] using pushed.integrable_comp_of_integrable if'
  · simp only [eq]
    have bound := Lax641446Proofs.ScoreReplacementCost.stage M (vertical M none) (2^l) j.count j.rate j.lower j.upper (cell old) w j.scale p m hp hm hs
    change (∫ x, |f (mapBatch x)| ∂batchLaw P l j) ≤ _
    have mab : Measurable (fun v => |f v|) := continuous_abs.measurable.comp mf
    rw [←integral_map pushed.measurable.aemeasurable mab.aestronglyMeasurable,pushed.map_eq]
    exact bound


private theorem ancestor {l : ℕ} (old : Names b l) (js : List Stage) (x : World M k l js) (w : Assignment b) :
    prefixCell k l js (cell (ending old js x) w) = cell old w := by
  induction js generalizing l with
  | nil => rfl
  | cons j js ih =>
    change parent l j.count k (prefixCell k (nextSize k l j) js (cell (ending (nextNames old x.1) js x.2) w)) = cell old w
    rw [ih]
    exact (Lax641446Proofs.ScoreCells.refinement old _ w).1

private theorem zero_after {l : ℕ} (old : Names b l) (js : List Stage) (x : World M k l js) :
    after old js 0 x = start l js x := by cases js <;> rfl

/--
---
conclusion: Lax641446.ScoreHistory.locality
---
Read every current cell from the final label using its successive
parent prefixes. Processed slots use their replacement paths and
untouched slots use their primary question blocks. This produces
an explicit truth table for each prefix score, with an arity given
by the sum of the padded list lengths.
-/
theorem locality {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ)
    (x : World M k l js) (w : Assignment b) :
    after old js t x w = table l js t x (cell (ending old js x) w) ∧
    endSize k l js = l+(js.map (fun j => j.count*(3*k))).sum := by
  induction js generalizing l t with
  | nil => cases t <;> simp [after,table,endSize]
  | cons j js ih =>
    let old' := nextNames old x.1
    have previous := ancestor (nextNames old x.1) js x.2 w
    have count := (ih old' 0 x.2).2
    constructor
    · cases t with
      | zero =>
        have rest := (ih old' 0 x.2).1
        rw [zero_after] at rest
        have ev (i : Fin j.count) : (x.1 i).1.1.eval w =
            (x.1 i).1.1.test (answers (cell old' w) i 0) := by
          exact congrArg (x.1 i).1.1.test ((Lax641446Proofs.ScoreCells.refinement old (fun i => questions (x.1 i)) w).2 i 0).symm
        simp only [after,start,Pi.add_apply,table,ending,Nat.zero_sub,if_true]
        change primary j x.1 w+start (nextSize k l j) js x.2 w=_
        simp only [primary,ev,rest,old']
        congr 1
        exact congrArg (fun u => j.scale*∑ i, (x.1 i).1.2*indicator ((x.1 i).1.1.test (answers u i 0))) previous.symm
      | succ t =>
        have rest := (ih old' t x.2).1
        simp only [after,Pi.add_apply,table,ending,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
        change actual old j x.1 w+after old' js t x.2 w=_
        simp only [actual,Lax641446Proofs.PresentedTrials.cells,rest,old']
        congr 1
        exact congrArg (fun u => j.scale*∑ i, onCell x.1 i u) previous.symm
    · simp only [endSize,List.map_cons,List.sum_cons,nextSize,add_assoc] at count ⊢
      exact count

/--
---
conclusion: Lax641446.ScoreHistory.deletion
---
The amplitude and every interpolated endpoint have absolute value at
most one. This holds simultaneously at all assignments and for every
choice of parent cells. The triangle inequality bounds removal of any
set of slots by its cardinality times the absolute scale.
-/
theorem deletion (P : Sampler M k) (l : ℕ) (j : Stage) :
    ∀ᵐ x ∂batchLaw P l j, ∀ (old : Names b l) w d (S : Finset (Fin j.count)),
      |selected old j d S x w| ≤ S.card*|j.scale| := by
  let μ := sampleLaw P (2^l) j.rate j.lower j.upper
  have one := Lax641446Proofs.PresentedTrials.distribution P (2^l) j.rate j.lower j.upper
  have prob : IsProbabilityMeasure μ := one.1
  have good := one.2.quasiMeasurePreserving.ae (Lax641446Proofs.ScoreReplacementCost.state_bound M (vertical M none) j.rate j.lower j.upper)
  let ok (z : Sample M k (2^l)) := ∀ (old : Names b l) w, |z.1.2*indicator (z.1.1.eval w)| ≤ 1 ∧ |trialScore old z w| ≤ 1
  have single : ∀ᵐ z ∂μ, ok z := good.mono fun z hz old w => hz w (cell old)
  have batch : ∀ᵐ x ∂batchLaw P l j, ∀ i, ok (x i) := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin j.count => μ) i).quasiMeasurePreserving.ae single
  filter_upwards [batch] with x hx
  intro old w d S
  rw [selected,abs_mul,mul_comm (S.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ) := Finset.sum_le_sum fun i _ => by cases d <;> first | exact (hx i old w).1 | exact (hx i old w).2
    _ = _ := by simp

/--
---
conclusion: Lax641446.ScoreHistory.range
---
Apply the subset bound to each full batch. The bounds hold
simultaneously for all earlier random query lists, so induction on the
stage list controls every intermediate score on the same event of
probability one.
-/
theorem range (P : Sampler M k) (l : ℕ) (js : List Stage) :
    ∀ᵐ x ∂worldLaw P l js, ∀ (old : Names b l) (w : Assignment b) (t : ℕ),
      |after old js t x w| ≤ (js.map (fun j => (j.count:ℝ)*|j.scale|)).sum := by
  induction js generalizing l with
  | nil => exact Eventually.of_forall fun x old w t => by cases t <;> simp [after]
  | cons j js ih =>
    let μ := batchLaw P l j
    let ν := worldLaw P (nextSize k l j) js
    have pr : IsProbabilityMeasure ν := probability P (nextSize k l j) js
    change ∀ᵐ x ∂μ.prod ν, _
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (deletion P l j),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (ih (nextSize k l j))] with x hx ht
    intro old w t
    simp only [List.map_cons,List.sum_cons]
    cases t with
    | zero =>
      change |primary j x.1 w+start (nextSize k l j) js x.2 w| ≤ _
      apply (abs_add_le ..).trans (add_le_add _ _)
      · simpa [selected,primary] using hx old w false Finset.univ
      · simpa only [zero_after] using ht (nextNames old x.1) w 0
    | succ t =>
      change |actual old j x.1 w+after (nextNames old x.1) js t x.2 w| ≤ _
      apply (abs_add_le ..).trans (add_le_add _ (ht (nextNames old x.1) w t))
      simpa [selected,actual] using hx old w true Finset.univ

private theorem cumulative (P : Sampler M k) (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m)
    {l : ℕ} (old : Names b l) (js : List Stage) (fits : ∀ j ∈ js, j.count*j.scale^2*p*m ≤ 4) (t : ℕ) (w : Assignment b) :
    let d := fun x : World M k l js => after old js t x w-start l js x w
    Measurable d ∧ Integrable d (worldLaw P l js) ∧ (∫ x, |d x| ∂worldLaw P l js) ≤ ((js.take t).map (allocation p m)).sum := by
  induction js generalizing l t with
  | nil => simp [after,start,measurable_const]
  | cons j js ih =>
    cases t with
    | zero => simp [after,measurable_const]
    | succ t =>
      let X := Batch M k l j
      let Y := World M k (nextSize k l j) js
      let μ := batchLaw P l j
      let ν := worldLaw P (nextSize k l j) js
      have pr : IsProbabilityMeasure μ := batch_probability P l j
      have pr' : IsProbabilityMeasure ν := probability P (nextSize k l j) js
      let d (x : X) := actual old j x w-primary j x w
      let f (o : Names b (nextSize k l j)) (y : Y) := after o js t y w-start (nextSize k l j) js y w
      let a : ℝ := ((js.take t).map (allocation p m)).sum
      have step := one P old j w p m hp hm (fits j (List.mem_cons_self ..))
      have tail (o : Names b (nextSize k l j)) := ih o (fun i hi => fits i (List.mem_cons_of_mem _ hi)) t
      let T (z : X × Y) := f (nextNames old z.1) z.2
      have mt : Measurable T :=
        (measurable_from_prod_countable_right (f := Function.uncurry f) (fun o => (tail o).1)).comp
          (((names_m old j).comp measurable_fst).prodMk measurable_snd)
      have me := mt.norm.stronglyMeasurable.integral_prod_right' (ν := ν)
      have bound (x : X) : (∫ y, ‖T (x,y)‖ ∂ν) ≤ a := by
        simpa only [Real.norm_eq_abs] using (tail (nextNames old x)).2.2
      have it : Integrable T (μ.prod ν) := (integrable_prod_iff mt.aestronglyMeasurable).mpr
        ⟨Eventually.of_forall fun x => (tail (nextNames old x)).2.1,
          .of_bound me.aestronglyMeasurable a (Eventually.of_forall fun x => by
            have nonneg : 0 ≤ ∫ y : Y, ‖T (x,y)‖ ∂ν := integral_nonneg (fun y => norm_nonneg (T (x,y)))
            rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
            exact bound x)⟩
      have bt : (∫ z, |T z| ∂μ.prod ν) ≤ a := by
        rw [integral_prod _ it.abs]
        apply (integral_mono it.abs.integral_prod_left (integrable_const a) (fun x => (tail (nextNames old x)).2.2)).trans_eq
        simp
      have id : Integrable (fun z : X × Y => d z.1) (μ.prod ν) := step.2.1.comp_fst ν
      have eq (z : X × Y) : after old (j::js) (t+1) z w-start l (j::js) z w = d z.1+T z := by
        dsimp [after,start,d,T,f]; ring
      change Measurable (fun z : X × Y => after old (j::js) (t+1) z w-start l (j::js) z w) ∧
        Integrable (fun z : X × Y => after old (j::js) (t+1) z w-start l (j::js) z w) (μ.prod ν) ∧
        (∫ z : X × Y, |after old (j::js) (t+1) z w-start l (j::js) z w| ∂μ.prod ν) ≤ _
      simp only [eq]
      refine ⟨(step.1.comp measurable_fst).add mt,id.add it,?_⟩
      change (∫ z : X × Y, |d z.1+T z| ∂μ.prod ν) ≤ allocation p m j+a
      apply (integral_mono (id.add it).abs (id.abs.add it.abs) fun z => abs_add_le ..).trans
      simp only [Pi.add_apply]
      rw [integral_add id.abs it.abs,integral_fun_fst (fun x => |d x|)]
      simpa using add_le_add step.2.2 bt

/--
---
conclusion: Lax641446.ScoreHistory.displacement
---
At each stage use the witness displacement bound conditional on the
previous question lists. For each realized refinement the same
inductive bound applies to the remaining independent batches. Integrate
the absolute-value triangle inequality over these products to obtain
the sum of the budgets through the chosen prefix.
-/
theorem displacement (P : Sampler M k) (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m)
    {l : ℕ} (old : Names b l) (js : List Stage) (fits : ∀ j ∈ js, j.count*j.scale^2*p*m ≤ 4) (t : ℕ) (w : Assignment b) :
    let d := fun x : World M k l js => after old js t x w-start l js x w
    Integrable d (worldLaw P l js) ∧ (∫ x, |d x| ∂worldLaw P l js) ≤ ((js.take t).map (allocation p m)).sum :=
  (cumulative P p m hp hm old js fits t w).2

end
end Lax641446Proofs.ScoreHistory
