import Lax641446.HistoryNoise
import Lax641446Proofs.FrozenScoreExperiment

namespace Lax641446Proofs.HistoryNoise
open MeasureTheory Filter Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.ScoreHistory Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials Lax641446.CellSmoothing
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b}
local instance namesSpace (b k : ℕ) : MeasurableSpace (Names b k) := ⊤
local instance namesDiscrete (b k : ℕ) : DiscreteMeasurableSpace (Names b k) := ⟨fun _ => trivial⟩

/--
---
conclusion: Lax641446.HistoryNoise.measurable
---
The first label is fixed. At subsequent levels the new question list
is a finite measurable function of the present programs and tags. For
each such list, reading the rest of the noise vectors is measurable
by induction.
-/
theorem measurable {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ) (w : Assignment b) :
    Measurable (fun z : World M k l js × Noise k l js => shift old js t z.1 z.2 w) := by
  induction js generalizing l t with
  | nil =>
    have m : Measurable (fun r : Vec (2^l) => r (cell old w)) := measurable_pi_apply _
    cases t <;> exact m.comp measurable_snd
  | cons j js ih =>
    have coord : Measurable (fun z : World M k l (j::js) × Noise k l (j::js) => z.2.1 (cell old w)) :=
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    cases t with
    | zero => exact coord
    | succ t =>
      let f (o : Names b (nextSize k l j)) (z : World M k (nextSize k l j) js × Noise k (nextSize k l j) js) := shift o js t z.1 z.2 w
      have mf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right (fun o => ih o t)
      have mn := Lax641446Proofs.ScoreHistory.names_m (M := M) (k := k) old j
      exact coord.add (mf.comp ((mn.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))

/--
---
conclusion: Lax641446.HistoryNoise.localization
---
The final label determines its ancestor at every earlier level.
Read the corresponding entries of the sampled noise vectors and add
them through the requested prefix.
-/
theorem localization {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ)
    (x : World M k l js) (r : Noise k l js) (w : Assignment b) :
    shift old js t x r w = Lax641446.HistoryNoise.table k l js t r (cell (ending old js x) w) := by
  induction js generalizing l t with
  | nil => cases t <;> rfl
  | cons j js ih =>
    have hp := Lax641446Proofs.ScoreHistory.ancestor old (j::js) x w
    cases t with
    | zero => exact congrArg r.1 hp.symm
    | succ t => exact congrArg₂ (·+·) (congrArg r.1 hp.symm) (ih (nextNames old x.1) t x.2 r.2)

/--
---
conclusion: Lax641446.HistoryNoise.support
---
Intersect the support bounds of all independent cell vectors. Reading
any cell respects its radius on this event. Consecutive prefixes share
their previous noises and differ by a single coordinate of the new
vector. The prefix norm is bounded by the sum of the radii.
-/
theorem support (k l : ℕ) (js : List Stage) (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i) :
    IsProbabilityMeasure (noiseLaw k l js ξ) ∧ ∀ᵐ r ∂noiseLaw k l js ξ,
      ∀ (old : Names b l) (x : World M k l js) (w : Assignment b) (t : ℕ),
      |shift old js t x r w| ≤ budget js ξ t ∧
      (t < js.length → |shift old js (t+1) x r w-shift old js t x r w| ≤ ξ (t+1)) := by
  induction js generalizing l ξ with
  | nil =>
    have v := Lax641446.CellSmoothing.product (2^l) (ξ 0) (pos 0)
    refine ⟨v.1,v.2.2.mono fun r hr old x w t => ⟨?_,by simp⟩⟩
    cases t <;> exact hr (cell old w)
  | cons j js ih =>
    let μ := law (2^l) (ξ 0)
    let ν := noiseLaw k (nextSize k l j) js (fun i => ξ (i+1))
    have v := Lax641446.CellSmoothing.product (2^l) (ξ 0) (pos 0)
    have tail := ih (nextSize k l j) (fun i => ξ (i+1)) (fun i => pos (i+1))
    have pr : IsProbabilityMeasure μ := v.1
    have pr' : IsProbabilityMeasure ν := tail.1
    refine ⟨inferInstanceAs (IsProbabilityMeasure (μ.prod ν)),?_⟩
    change ∀ᵐ r ∂μ.prod ν, _
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae v.2.2,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae tail.2] with r ha ht
    intro old x w t
    have next (t) := ht (nextNames old x.1) x.2 w t
    cases t with
    | zero =>
      refine ⟨ha (cell old w),fun _ => ?_⟩
      simp only [shift,add_sub_cancel_left]
      have cap := (next 0).1
      cases js <;> exact cap
    | succ t =>
      refine ⟨(abs_add_le ..).trans (add_le_add (ha (cell old w)) (next t).1),?_⟩
      intro h
      simp only [shift,add_sub_add_left_eq_sub]
      exact (next t).2 (by simpa using h)

/--
---
conclusion: Lax641446.HistoryNoise.key_local
---
Read the frozen primary score from its own question block. The other
block determines both the actual prefix score and every ancestral
noise entry. Their sum lies inside the prescribed rounding interval
on a common event of probability one, giving the semantic key's
locality condition.
-/
theorem key_local (P : Sampler M k) {q l : ℕ} (C : Coding b q) (old : Names b l) (js : List Stage)
    (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i) (t u : ℕ) (arity : C.arity=endSize k 0 js+endSize k l js)
    (radius : 2*(js.map (fun j => (j.count:ℝ)*|j.scale|)).sum + budget js ξ u ≤ C.radius) :
    ∀ᵐ z ∂(Lax641446.FrozenScoreExperiment.law P l js).prod (noiseLaw k l js ξ),
      C.Local (Lax641446.FrozenScoreExperiment.score old js t z.1 + shift old js u z.1.2 z.2) := by
  let μ := Lax641446.FrozenScoreExperiment.law P l js
  let ν := noiseLaw k l js ξ
  have whole := Lax641446.FrozenScoreExperiment.bounds P l js
  have ns := Lax641446.HistoryNoise.support (M := M) k l js ξ pos
  have pμ : IsProbabilityMeasure μ := whole.1
  have pν : IsProbabilityMeasure ν := ns.1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae whole.2,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae ns.2] with z hz hn
  constructor
  · rw [arity]
    let origin : Names b 0 := Fin.elim0
    let nf := ending origin js z.1.1
    let na := ending old js z.1.2
    refine ⟨Fin.addCases nf na,fun a =>
      let left := number _ (fun i => a (Fin.castAdd _ i))
      let right := number _ (fun j => a (Fin.natAdd _ j))
      Lax641446.ScoreHistory.table 0 js 0 z.1.1 left + Lax641446.ScoreHistory.table l js t z.1.2 right +
      Lax641446.HistoryNoise.table k l js u z.2 right,?_⟩
    funext w
    have frozen := (Lax641446.ScoreHistory.locality origin js 0 z.1.1 w).1
    have init : after origin js 0 z.1.1 = start 0 js z.1.1 := by cases js <;> rfl
    rw [init] at frozen
    have curr := (Lax641446.ScoreHistory.locality old js t z.1.2 w).1
    simp only [Lax641446.FrozenScoreExperiment.score,Pi.add_apply,frozen,curr,Lax641446.HistoryNoise.localization]
    simp [cell,restrictBits,nf,na]
    rfl
  · intro w
    exact ((abs_add_le ..).trans (add_le_add (hz old t w) (hn old z.1.2 w u).1)).trans radius

/--
---
conclusion: Lax641446.HistoryNoise.added
---
Take the product with any probability law for the presented history,
including a law that forces a slot. The common support event controls
the new noise at every history and witness. Integrating preserves the
single-radius bound.
-/
theorem added {l : ℕ} (old : Names b l) (js : List Stage) (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i)
    (μ : Measure (World M k l js)) [IsProbabilityMeasure μ] (t : ℕ) (valid : t < js.length) (w : Assignment b) :
    let diff := fun z : World M k l js × Noise k l js => shift old js (t+1) z.1 z.2 w-shift old js t z.1 z.2 w
    Integrable diff (μ.prod (noiseLaw k l js ξ)) ∧ (∫ z, |diff z| ∂μ.prod (noiseLaw k l js ξ)) ≤ ξ (t+1) := by
  let ν := noiseLaw k l js ξ
  have sup := Lax641446.HistoryNoise.support (M := M) k l js ξ pos
  have pr : IsProbabilityMeasure ν := sup.1
  let f := fun z : World M k l js × Noise k l js => shift old js (t+1) z.1 z.2 w-shift old js t z.1 z.2 w
  have m : Measurable f := (Lax641446.HistoryNoise.measurable old js (t+1) w).sub (Lax641446.HistoryNoise.measurable old js t w)
  have cap : ∀ᵐ z ∂μ.prod ν, |f z| ≤ ξ (t+1) := ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae sup.2).mono
    fun z h => (h old z.1 w t).2 valid
  have int : Integrable f (μ.prod ν) := .of_bound m.aestronglyMeasurable _ cap
  exact ⟨int,(integral_mono_ae int.abs (integrable_const _) cap).trans_eq (by simp)⟩

/--
---
conclusion: Lax641446.HistoryNoise.cumulative
---
The frozen background cancels in the actual score displacement. Apply
the prefix replacement estimate to that displacement. On the same
product space, all preceding selected noises are bounded by the sum
of their radii. Integrate the triangle inequality for the raw pair.
-/
theorem cumulative (P : Sampler M k) (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m)
    {l : ℕ} (old : Names b l) (js : List Stage) (fits : ∀ j ∈ js, j.count*j.scale^2*p*m ≤ 4)
    (ξ : ℕ → ℝ) (pos : ∀ i, 0 < ξ i) (t u : ℕ) (w : Assignment b) :
    let μ := (Lax641446.FrozenScoreExperiment.law P l js).prod (noiseLaw k l js ξ)
    let diff := fun z : Lax641446.FrozenScoreExperiment.Sample M k l js × Noise k l js =>
      Lax641446.FrozenScoreExperiment.score old js t z.1 w + shift old js u z.1.2 z.2 w - Lax641446.FrozenScoreExperiment.score old js 0 z.1 w
    Integrable diff μ ∧ (∫ z, |diff z| ∂μ) ≤ ((js.take t).map (allocation p m)).sum + budget js ξ u := by
  let X := Lax641446.FrozenScoreExperiment.Sample M k l js
  let μ := Lax641446.FrozenScoreExperiment.law P l js
  let ν := noiseLaw k l js ξ
  have sup := Lax641446.HistoryNoise.support (M := M) k l js ξ pos
  have pr : IsProbabilityMeasure ν := sup.1
  have px : IsProbabilityMeasure μ := (Lax641446.FrozenScoreExperiment.bounds P l js).1
  let f (z : X) := Lax641446.FrozenScoreExperiment.score old js t z w-Lax641446.FrozenScoreExperiment.score old js 0 z w
  let g (z : X × Noise k l js) := shift old js u z.1.2 z.2 w
  have mG : Measurable g := (Lax641446.HistoryNoise.measurable old js u w).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have cap : ∀ᵐ z ∂μ.prod ν, |g z| ≤ budget js ξ u := ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae sup.2).mono
    (fun z h => (h old z.1.2 w u).1)
  have ig : Integrable g (μ.prod ν) := .of_bound mG.aestronglyMeasurable _ cap
  have bg : (∫ z, |g z| ∂μ.prod ν) ≤ budget js ξ u := (integral_mono_ae ig.abs (integrable_const _) cap).trans_eq (by simp)
  have h := Lax641446.FrozenScoreExperiment.displacement P p m hp hm old js fits t w
  have iF : Integrable (fun z : X × Noise k l js => f z.1) (μ.prod ν) := h.1.comp_fst ν
  dsimp only
  simp_rw [add_sub_right_comm (_ : ℝ) (shift _ _ _ _ _ _) _]
  refine ⟨iF.add ig,?_⟩
  change (∫ z : X × Noise k l js, |f z.1+g z| ∂μ.prod ν) ≤ _
  apply (integral_mono (iF.add ig).abs (iF.abs.add ig.abs) fun z => abs_add_le ..).trans
  simp only [Pi.add_apply]
  rw [integral_add iF.abs ig.abs,integral_fun_fst (fun x => |f x|)]
  simpa using add_le_add h.2 bg

end
end Lax641446Proofs.HistoryNoise
