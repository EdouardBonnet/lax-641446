import Lax641446.HistorySplit
import Lax641446Proofs.CumulativeComparison

namespace Lax641446Proofs.HistorySplit
open MeasureTheory Set Filter Lax641446.ScoreKeys Lax641446.ScoreHistory Lax641446.RoundedScores
open Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.HistorySplit
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
variable {b k : ℕ} {M : Tests b}
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

private theorem batchProb (P : Sampler M k) (l : ℕ) (s : Stage) : IsProbabilityMeasure (batchLaw P l s) := by
  have := (Lax641446.PresentedTrials.distribution P (2^l) s.rate s.lower s.upper).1
  unfold batchLaw; infer_instance

/--
---
conclusion: Lax641446.HistorySplit.independent
---
Reassociate each product in the prefix. The empty prefix is the point
mass on its unique history. This identifies the joint distribution of
the prefix and suffix with the product of their full laws.
-/
theorem independent (P : Sampler M k) (l : ℕ) (pre post : List Stage) :
    MeasurePreserving (split (M:=M) (k:=k) l pre post) (worldLaw P l (pre++post))
      ((worldLaw P l pre).prod (worldLaw P (endSize k l pre) post)) := by
  induction pre generalizing l with
  | nil =>
    have := Lax641446.ScoreHistory.probability P l post
    change MeasurePreserving (fun x : World M k l post => ((),x)) (worldLaw P l post) ((Measure.dirac ()).prod (worldLaw P l post))
    exact ⟨measurable_const.prodMk measurable_id,(Measure.dirac_prod (ν:=worldLaw P l post) ()).symm⟩
  | cons s pre ih =>
    let l' := nextSize k l s
    have := batchProb P l s
    have := Lax641446.ScoreHistory.probability P l' pre
    have := Lax641446.ScoreHistory.probability P (endSize k l' pre) post
    have := Lax641446.ScoreHistory.probability P l' (pre++post)
    exact (measurePreserving_prodAssoc (batchLaw P l s) (worldLaw P l' pre) (worldLaw P (endSize k l' pre) post)).symm.comp ((MeasurePreserving.id _).prod (ih l'))

/--
---
conclusion: Lax641446.HistorySplit.score
---
Every processed batch contributes its full actual score. The suffix
starts at the query list obtained from those batches and undergoes the
remaining updates.
-/
theorem score {l : ℕ} (o : Names b l) (pre post : List Stage) (t : ℕ) (x : World M k l (pre++post)) :
    let z := split l pre post x
    after o (pre++post) (pre.length+t) x=after o pre pre.length z.1+after (ending o pre z.1) post t z.2 := by
  induction pre generalizing l with
  | nil => simp [split,after,ending] ; rfl
  | cons s pre ih =>
    simp only [List.cons_append,List.length_cons,Nat.succ_add,after,split,ending]
    rw [ih (nextNames o x.1) x.2,add_assoc] ; rfl

private theorem conditioned {X Y N : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace N]
    [Countable N] [MeasurableSingletonClass N] (μ : Measure X) (τ : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
    (code : X → N) (mc : Measurable code) (f : N → Y → ℝ) (B : ℝ)
    (uniform : ∀ o, Measurable (f o) ∧ Integrable (f o) τ ∧ (∫ y, |f o y| ∂τ)≤B) :
    let T := fun z : X × Y => f (code z.1) z.2
    Measurable T ∧ Integrable T (μ.prod τ) ∧ (∫ z, |T z| ∂μ.prod τ)≤B := by
  let T (z : X × Y) := f (code z.1) z.2
  have mf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right (fun o => (uniform o).1)
  have mixed : Measurable (fun z : X × Y => (code z.1,z.2)) := (mc.comp measurable_fst).prodMk measurable_snd
  have mt : Measurable T := mf.comp mixed
  have normBound (x : X) : (∫ y, ‖T (x,y)‖ ∂τ)≤B := (uniform (code x)).2.2
  have norms := mt.norm.stronglyMeasurable.integral_prod_right' (ν:=τ)
  have it : Integrable T (μ.prod τ) := (integrable_prod_iff mt.aestronglyMeasurable).2 ⟨Eventually.of_forall (fun x => (uniform (code x)).2.1),
    .of_bound norms.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg (T (x,y)))]; exact normBound x)⟩
  refine ⟨mt,it,?_⟩
  dsimp only
  change (∫ z, |T z| ∂μ.prod τ)≤B
  rw [integral_prod _ it.abs]
  exact (integral_mono it.abs.integral_prod_left (integrable_const B) normBound).trans_eq (by simp)

/--
---
conclusion: Lax641446.HistorySplit.update
---
In the score difference, the processed prefix and the unprocessed
suffix cancel. Condition on the entire prefix and apply the one-batch
bound at its terminal query list. Integrating this uniform bound and
using the product law gives the stated witness displacement.
-/
theorem update (P : Sampler M k) {l : ℕ} (o : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (p : ℝ) (m : ℕ) (hp : 0<p) (hm : 0<m) (fits : s.count*s.scale^2*p*m≤4) (w : Assignment b) :
    let js := pre++s::post
    let d := fun x : World M k l js => after o js (pre.length+1) x w-after o js pre.length x w
    Measurable d ∧ Integrable d (worldLaw P l js) ∧ (∫ x, |d x| ∂worldLaw P l js)≤allocation p m s := by
  let j := endSize k l pre
  let μ := worldLaw P l pre
  let τ := batchLaw P j s
  let ν := worldLaw P (nextSize k j s) post
  have : IsProbabilityMeasure μ := Lax641446.ScoreHistory.probability P l pre
  have : IsProbabilityMeasure τ := batchProb P j s
  have : IsProbabilityMeasure ν := Lax641446.ScoreHistory.probability P (nextSize k j s) post
  let t (u : Names b j) (y : Batch M k j s) := actual u s y w-primary s y w
  have step (u : Names b j) := Lax641446Proofs.ScoreHistory.one P u s w p m hp hm fits
  let T (z : World M k l pre × Batch M k j s) := t (ending o pre z.1) z.2
  have terminal : Measurable (ending (M:=M) (k:=k) o pre) := Lax641446Proofs.CumulativeComparison.end_m (M:=M) (k:=k) o pre
  have joint := conditioned μ τ (ending (M:=M) (k:=k) o pre) terminal t (allocation p m s) step
  have mt : Measurable T := joint.1
  have it : Integrable T (μ.prod τ) := joint.2.1
  let project (x : World M k l (pre++s::post)) := let z := split l pre (s::post) x; (z.1,z.2.1)
  have pres : MeasurePreserving project (worldLaw P l (pre++s::post)) (μ.prod τ) :=
    ((MeasurePreserving.id μ).prod (measurePreserving_fst (μ:=τ) (ν:=ν))).comp (Lax641446.HistorySplit.independent P l pre (s::post))
  have init (u : Names b (nextSize k j s)) (x : World M k (nextSize k j s) post) : after u post 0 x=start _ post x := by cases post <;> rfl
  have eq (x : World M k l (pre++s::post)) : after o (pre++s::post) (pre.length+1) x w-after o (pre++s::post) pre.length x w=T (project x) := by
    have a := congrFun (Lax641446.HistorySplit.score o pre (s::post) 1 x) w
    have b := congrFun (Lax641446.HistorySplit.score o pre (s::post) 0 x) w
    simp only [Nat.add_zero] at b
    rw [a,b]
    dsimp only [Pi.add_apply,after,start,T,t,project]
    rw [init]; ring
  dsimp only
  simp only [eq]
  refine ⟨mt.comp pres.measurable,pres.integrable_comp_of_integrable it,?_⟩
  have ma : Measurable (fun z => |T z|) := continuous_abs.measurable.comp mt
  rw [←integral_map pres.measurable.aemeasurable ma.aestronglyMeasurable,pres.map_eq]
  exact joint.2.2

end
end Lax641446Proofs.HistorySplit
