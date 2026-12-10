import Lax641446.FrozenScoreExperiment
import Lax641446Proofs.ScoreHistory
import Mathlib.MeasureTheory.Group.Convolution

namespace Lax641446Proofs.FrozenScoreExperiment
open MeasureTheory Filter Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.ScoreHistory
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.WidthThreshold
open Lax641446.FrozenScoreExperiment Lax641446.FiniteWeights
open scoped MeasureTheory Classical
noncomputable section
variable {b k : ℕ} {M : Tests b}
namespace Slots
open Lax641446.PrimaryScoreLaw

local instance demandPr (Q : Law (Predicate b)) (ss : List ℝ) : IsProbabilityMeasure (demand Q ss) :=
  (Lax641446Proofs.PrimaryScoreLaw.probability Q ss).1

private def one (s : ℝ) (z : Predicate b × ℝ) : Score b := fun w => s*z.2*indicator (z.1 w)
private theorem one_m (s : ℝ) : Measurable (one (b := b) s) := by
  apply measurable_pi_lambda
  intro w
  exact (measurable_const.mul measurable_snd).mul ((measurable_of_finite indicator).comp ((measurable_pi_apply w).comp measurable_fst))

private def inc (Q : Law (Predicate b)) (s : ℝ) := ((pmf Q).toMeasure.prod amplitude).map (one s)
local instance incPr (Q : Law (Predicate b)) (s : ℝ) : IsProbabilityMeasure (inc Q s) :=
  Measure.isProbabilityMeasure_map (one_m s).aemeasurable

private theorem cons_conv (Q : Law (Predicate b)) (s : ℝ) (ss : List ℝ) :
    demand Q (s::ss) = (inc Q s) ∗ (demand Q ss) := by
  let μ := (pmf Q).toMeasure.prod amplitude
  let ν := demand Q ss
  have h := ((one_m (b := b) s).measurePreserving μ).prod (MeasurePreserving.id ν)
  have ms : Measurable (fun z : Score b × Score b => z.1 + z.2) := measurable_fst.add measurable_snd
  change (μ.prod ν).map (update s) = ((μ.map (one s)).prod ν).map _
  rw [←h.map_eq,Measure.map_map ms h.measurable]
  congr 1
  funext z w
  exact add_comm _ _

theorem append (Q : Law (Predicate b)) (ss ts : List ℝ) :
    demand Q (ss++ts) = (demand Q ss) ∗ (demand Q ts) := by
  induction ss with
  | nil => change demand Q ts = (Measure.dirac 0) ∗ (demand Q ts); simp
  | cons s ss ih =>
    rw [List.cons_append,cons_conv,ih,cons_conv,Measure.conv_assoc]

theorem perm {ss ts : List ℝ} (Q : Law (Predicate b)) (equiv : ss.Perm ts) : demand Q ss = demand Q ts := by
  induction equiv with
  | nil => rfl
  | cons s _ ih => rw [cons_conv,ih,cons_conv]
  | swap a b ss =>
    rw [cons_conv Q b (a::ss),cons_conv Q a ss,cons_conv Q a (b::ss),cons_conv Q b ss,
      ←Measure.conv_assoc,←Measure.conv_assoc,Measure.conv_comm (inc Q b) (inc Q a)]
  | trans _ _ ih ij => exact ih.trans ij
end Slots

private theorem twice (js : List Stage) : (weights js++weights js).Perm (Lax641446.DemandSlots.scales (stages js)) := by
  induction js with
  | nil => exact List.Perm.nil
  | cons j js ih =>
    let A := List.replicate j.count j.scale
    let B := weights js
    change ((A++B)++(A++B)).Perm (List.replicate (2*j.count) j.scale ++ Lax641446.DemandSlots.scales (stages js))
    rw [two_mul,List.replicate_add]
    exact (by simpa only [List.append_assoc] using ((List.perm_append_comm_assoc B A B).append_left A).trans ((ih.append_left A).append_left A))

private theorem initial {l : ℕ} (old : Names b l) (js : List Stage) (x : World M k l js) : after old js 0 x = start l js x := by
  cases js <;> rfl

/--
---
conclusion: Lax641446.FrozenScoreExperiment.demand
---
The independent halves each have the primary demand law on their
scales. Their sum has the convolution of those laws. Associativity
and commutativity let us group the two equal-scale batches at every
stage, recovering the full list of primary slots in paper order.
-/
theorem demand (P : Sampler M k) {l : ℕ} (old : Names b l) (js : List Stage) :
    MeasurePreserving (score old js 0) (law P l js)
      (Lax641446.PrimaryScoreLaw.demand (vertical M none) (Lax641446.DemandSlots.scales (stages js))) := by
  have prob (a : ℕ) := Lax641446Proofs.ScoreHistory.probability P a js
  have law (a : ℕ) := Lax641446Proofs.ScoreHistory.demand_marginal P a js
  have product := (law 0).prod (law l)
  let Q := vertical M none
  let μ := Lax641446.PrimaryScoreLaw.demand Q (weights js)
  have ms : Measurable (fun z : Score b × Score b => z.1+z.2) := measurable_fst.add measurable_snd
  rw [←Slots.perm Q (twice js),Slots.append]
  have eq : score (k := k) (M := M) old js 0 = (fun z : Score b × Score b => z.1+z.2) ∘ Prod.map (start 0 js) (start l js) := by
    funext z; simp [score,initial]
  rw [eq]
  exact (ms.measurePreserving (μ.prod μ)).comp product

/--
---
conclusion: Lax641446.FrozenScoreExperiment.evaluated
---
Push witness evaluation through the demand marginal. The resulting
scalar expectations are precisely the recursive independent-slot
integrals, including for locally bounded tests of the witness score.
-/
theorem evaluated (P : Sampler M k) {l : ℕ} (old : Names b l) (js : List Stage) (w : Assignment b)
    (g : ℝ → ℝ) (mg : Measurable g) (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (∫ x, g (score old js 0 x w) ∂law P l js) = Lax641446.TruthSlots.stack (vertical M none)
      (Lax641446.DemandSlots.scales (stages js)) (fun B => g (B w)) 0 := by
  have h := demand P old js
  have m : Measurable (fun B : Score b => g (B w)) := mg.comp (measurable_pi_apply w)
  rw [←integral_map h.measurable.aemeasurable m.aestronglyMeasurable,h.map_eq]
  exact Lax641446Proofs.PrimaryScoreLaw.expectation _ _ w g mg bounded

/--
---
conclusion: Lax641446.FrozenScoreExperiment.locality
---
Concatenate the question lists giving the frozen primary score and
the actual unfrozen prefix. Split a final answer string into these
blocks and add the two real table entries. The frozen list is used
only for reading the result.
-/
theorem locality {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ) (x : Lax641446.FrozenScoreExperiment.Sample M k l js) :
    ∃ (names : Names b (endSize k 0 js + endSize k l js)) (f : Cube (endSize k 0 js + endSize k l js) → ℝ),
      ∀ w, score old js t x w = f (restrictBits names w) := by
  let origin : Names b 0 := Fin.elim0
  let nf := ending origin js x.1
  let na := ending old js x.2
  refine ⟨Fin.addCases nf na,fun a => table 0 js 0 x.1 (number _ (fun i => a (Fin.castAdd _ i))) +
    table l js t x.2 (number _ (fun j => a (Fin.natAdd _ j))),?_⟩
  intro w
  have frozen := (Lax641446Proofs.ScoreHistory.locality origin js 0 x.1 w).1
  rw [initial] at frozen
  have current := (Lax641446Proofs.ScoreHistory.locality old js t x.2 w).1
  change start 0 js x.1 w+after old js t x.2 w=_
  rw [frozen,current]
  simp [restrictBits,cell,nf,na]
  rfl

/--
---
conclusion: Lax641446.FrozenScoreExperiment.bounds
---
Both independent halves have mass one. The frozen primary and every
actual unfrozen prefix obey the same uniform bound. Add their two
bounds at each assignment on the joint full-measure event.
-/
theorem bounds (P : Sampler M k) (l : ℕ) (js : List Stage) :
    IsProbabilityMeasure (law P l js) ∧ ∀ᵐ x ∂law P l js, ∀ (old : Names b l) (t : ℕ) (w : Assignment b),
      |score old js t x w| ≤ 2*(js.map (fun j => (j.count:ℝ)*|j.scale|)).sum := by
  have prob (a : ℕ) := Lax641446Proofs.ScoreHistory.probability P a js
  refine ⟨by unfold law; infer_instance,?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := worldLaw P 0 js) (ν := worldLaw P l js)).ae (Lax641446Proofs.ScoreHistory.range P 0 js),
    (Measure.quasiMeasurePreserving_snd (μ := worldLaw P 0 js) (ν := worldLaw P l js)).ae (Lax641446Proofs.ScoreHistory.range P l js)] with z hf ha
  intro old t w
  have cap := hf (Fin.elim0 : Names b 0) w 0
  rw [initial] at cap
  simpa only [score,Pi.add_apply,two_mul] using (abs_add_le ..).trans (add_le_add cap (ha old w t))

/--
---
conclusion: Lax641446.FrozenScoreExperiment.displacement
---
The frozen background is identical in both evaluations. Its
contribution cancels pointwise, and integrating this difference over
the frozen law of mass one leaves the unfrozen prefix estimate.
-/
theorem displacement (P : Sampler M k) (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m)
    {l : ℕ} (old : Names b l) (js : List Stage) (fits : ∀ j ∈ js, j.count*j.scale^2*p*m ≤ 4) (t : ℕ) (w : Assignment b) :
    let d := fun x : Lax641446.FrozenScoreExperiment.Sample M k l js => score old js t x w-score old js 0 x w
    Integrable d (law P l js) ∧ (∫ x, |d x| ∂law P l js) ≤ ((js.take t).map (allocation p m)).sum := by
  have prob (a : ℕ) := Lax641446Proofs.ScoreHistory.probability P a js
  have h := Lax641446Proofs.ScoreHistory.displacement P p m hp hm old js fits t w
  dsimp only at h ⊢
  simp only [score,Pi.add_apply,initial,add_sub_add_left_eq_sub]
  refine ⟨h.1.comp_snd (worldLaw P 0 js),?_⟩
  rw [law,integral_fun_snd (fun y => |after old js t y w-start l js y w|)]
  simpa using h.2

end
end Lax641446Proofs.FrozenScoreExperiment
