import Lax641446.AmplitudeVariation
import Lax641446Proofs.SharedSlotPath
import Lax641446Proofs.GradientEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Lax641446Proofs.AmplitudeVariation
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.FiniteWeights Lax641446.GradientChain Lax641446.SharedSlotPath
open Lax641446.AmplitudeVariation Lax641446.ScoreCells Lax641446.ScoreKeys
open Lax641446.HistoryAmplitudes Lax641446Proofs.ScoreErasureProduct
open scoped Classical Interval
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

/--
---
conclusion: Lax641446.AmplitudeVariation.interval
---
Use the fundamental theorem of calculus between the two amplitudes.
The derivative is bounded and measurable, and its absolute value is
bounded by the given nonnegative integrand. Enlarge the interval to
the entire amplitude range. Four times the sampling integral contains
this full Lebesgue integral and a nonnegative atom at zero.
-/
theorem interval (f g : ℝ → ℝ) (m : Measurable g) (nonneg : ∀ u, 0≤g u) (C : ℝ) (cap : ∀ u, g u≤C)
    (der : ∀ u, ∃ d, HasDerivAt f d u ∧ |d|≤g u) (a b : ℝ) (ha : |a|≤1) (hb : |b|≤1) :
    |f a-f b|≤4*∫ u, g u ∂Lax641446.PrimaryScoreLaw.amplitude := by
  let d := deriv f
  have h u : HasDerivAt f (d u) u ∧ |d u|≤g u := by
    obtain ⟨v,hv,bv⟩ := der u
    simpa only [d,hv.deriv] using And.intro hv bv
  have integr {p : ℝ → ℝ} (mp : Measurable p) (bd : ∀ x, |p x|≤C) (x y : ℝ) : IntervalIntegrable p volume x y := by
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc x y)) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact Integrable.of_bound mp.aestronglyMeasurable C (Filter.Eventually.of_forall bd)
  have ig := integr m (fun u => (abs_of_nonneg (nonneg u)).le.trans (cap u))
  have id := integr (measurable_deriv f) (fun u => (h u).2.trans (cap u))
  have ordered (x y : ℝ) (order : x≤y) (hx : -1≤x) (hy : y≤1) : |f y-f x|≤∫ u in (-1:ℝ)..1,g u := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (h u).1) (id x y)]
    apply (intervalIntegral.abs_integral_le_integral_abs order).trans
    apply (intervalIntegral.integral_mono order (id x y).abs (ig x y) (fun u => (h u).2)).trans
    exact intervalIntegral.integral_mono_interval hx order hy (Filter.Eventually.of_forall nonneg) (ig (-1) 1)
  have all : |f a-f b|≤∫ u in (-1:ℝ)..1,g u := by
    rcases le_total b a with le|le
    · exact ordered b a le (abs_le.mp hb).1 (abs_le.mp ha).2
    · rw [abs_sub_comm]; exact ordered a b le (abs_le.mp ha).1 (abs_le.mp hb).2
  rw [Lax641446Proofs.PrimaryScoreLaw.amplitude_average g m C (fun u => (abs_of_nonneg (nonneg u)).le.trans (cap u))]
  linarith only [all,nonneg 0]

private theorem picked {l : ℕ} (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count)
    (x : World M k l (pre++s::post)) (a : ℝ) :
    let read := fun y => Lax641446.HistoryMarks.pick l pre s post y i
    read (retune l pre s post i a x)=(((read x).1.1,a),(read x).2) := by
  induction pre generalizing l with
  | nil => simp [Lax641446.HistoryMarks.pick,retune,insertTrial]; rfl
  | cons q pre ih => exact ih x.2

theorem sample_curve (D : Test H M) (i : Fin D.count) (x : History H M) (a : ℝ) :
    sample D i (curve D i x a)=(((sample D i x).1.1,a),(sample D i x).2) := by
  have cancel {r s : List Stage} (e : r=s) (y : World M k 0 s) : (e ▸ (e.symm ▸ y) : World M k 0 s)=y := by subst r; rfl
  simpa only [sample,curve,cancel] using picked D.pre D.stage D.post (D.slot i) (D.split ▸ x.2) a

private theorem retune_m (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (i : Fin s.count) :
    Measurable (fun z : World M k l (pre++s::post) × ℝ => retune l pre s post i z.2 z.1) := by
  induction pre generalizing l with
  | nil =>
    apply Measurable.prodMk _ (measurable_snd.comp measurable_fst)
    apply measurable_pi_lambda
    intro j
    have at' (u : Fin s.count) : Measurable (fun z : (Batch M k l s × World M k (nextSize k l s) post) × ℝ => z.1.1 u) :=
      (measurable_pi_apply u).comp (measurable_fst.comp measurable_fst)
    by_cases eq : j=i
    · subst j
      simp only [insertTrial,Function.update_self]
      exact (((measurable_fst.comp measurable_fst).comp (at' i)).prodMk measurable_snd).prodMk (measurable_snd.comp (at' i))
    · simpa only [retune,insertTrial,Function.update_of_ne eq] using at' j
  | cons q pre ih =>
    exact (measurable_fst.comp measurable_fst).prodMk ((ih (nextSize k l q)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private theorem curve_joint (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count) :
    Measurable (fun z : Lax641446.FrozenScoreExperiment.Sample M k 0 js × ℝ =>
      ((z.1.1,eq.symm ▸ retune 0 pre s post i z.2 (eq ▸ z.1.2)) : Lax641446.FrozenScoreExperiment.Sample M k 0 js)) := by
  subst js
  exact (measurable_fst.comp measurable_fst).prodMk ((retune_m (M:=M) (k:=k) 0 pre s post i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem curve_m (D : Test H M) (i : Fin D.count) : Measurable (Function.uncurry (curve D i)) :=
  curve_joint H.history D.pre D.stage D.post D.split (D.slot i)

private theorem sample_joint (P : Sampler M k) (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count) :
    Measurable (fun x : Lax641446.FrozenScoreExperiment.Sample M k 0 js => Lax641446.HistoryMarks.pick 0 pre s post (eq ▸ x.2) i) := by
  subst js
  exact (measurable_pi_apply i).comp ((Lax641446.HistoryMarks.batch_marginal P 0 pre s post).measurable.comp measurable_snd)

theorem sample_m (D : Test H M) (P : Sampler M k) (i : Fin D.count) : Measurable (sample D i) :=
  sample_joint P H.history D.pre D.stage D.post D.split (D.slot i)

theorem address_m (js : List Stage) (t : ℕ) (w : Assignment b) :
    Measurable (fun x : Lax641446.FrozenScoreExperiment.Sample M k 0 js => Lax641446.HistoryPath.address js t x w) := by
  let read (o : Names b (endSize k 0 js)) := Lax641446.GradientChain.normalize _ (Lax641446.HistoryVariation.project k 0 js t (cell o w))
  have eq (x : Lax641446.FrozenScoreExperiment.Sample M k 0 js) : Lax641446.HistoryPath.address js t x w=read (ending Fin.elim0 js x.2) :=
    congrArg (Lax641446.GradientChain.normalize _) (Lax641446.HistoryVariation.ancestor Fin.elim0 js t x.2 w).symm
  rw [funext eq]
  exact (measurable_of_finite read).comp ((Lax641446Proofs.CumulativeComparison.end_m Fin.elim0 js).comp measurable_snd)

theorem hit_m (D : Test H M) (P : Sampler M k) (i : Fin D.count) (u) : Measurable (fun x => hit D i x u) := by
  let J := D.pre.length+1
  have program := (measurable_fst.comp measurable_fst).comp (sample_m D P i)
  have ev (w : Assignment b) : Measurable (fun x => (sample D i x).1.1.eval w) :=
    (measurable_of_finite (fun p : Program b k => p.eval w)).comp program
  have evt : MeasurableSet {x : History H M | ∃ w, Lax641446.HistoryPath.address H.history J x w=u ∧ (sample D i x).1.1.eval w=true} := by
    simp only [Set.ofPred_exists,Set.ofPred_and]
    exact MeasurableSet.iUnion fun w => (measurableSet_eq_fun (address_m _ _ w) measurable_const).inter (measurableSet_eq_fun (ev w) measurable_const)
  exact Measurable.ite evt measurable_const measurable_const

theorem mass_regular (D : Test H M) (P : Sampler M k) (i : Fin D.count) (h : Score b → Bool) (mh : Measurable h) :
    Regular (mass D i h) := by
  apply Lax641446Proofs.ScoreMarginals.reg_sum
  intro u _
  let K := fun x => vector (M:=M) H h (D.pre.length+1) x u
  have r : Regular K := Lax641446Proofs.GradientChain.vector_regular H P h mh _ u
  obtain ⟨C,bd⟩ := r.2
  refine ⟨((measurable_of_finite indicator).comp (hit_m D P i u)).mul (continuous_abs.measurable.comp r.1),|C|,fun x => ?_⟩
  change abs (indicator (hit D i x u) * |K x|) ≤ |C|
  cases hit D i x u <;> simp [indicator,(bd x).trans (le_abs_self C)]

theorem mass_nonneg (D : Test H M) (i : Fin D.count) (h : Score b → Bool) (x) : 0≤mass D i h x :=
  Finset.sum_nonneg fun u _ => mul_nonneg (by cases hit D i x u <;> norm_num [indicator]) (abs_nonneg _)

/--
---
conclusion: Lax641446.AmplitudeVariation.oscillation
---
On a shared slot the amplitude derivative is the scale times the sum
of the gradients on its positive cells. The partition and primary
program stay fixed along the path, so these are exactly the positive
cells of the retuned history. Bound the absolute sum by the sum of
absolute values and apply the interval estimate.
-/
theorem oscillation (D : Test H M) (P : Sampler M k) (i : Fin D.count) (x : History H M)
    (shared : (sample D i x).2.1=none) (h : Score b → Bool) (mh : Measurable h)
    (a b' : ℝ) (ha : |a|≤1) (hb : |b'|≤1) :
    let t := D.pre.length+1
    let f := fun u => Lax641446.AdjacentNoise.average H D.pre.length t h (curve D i x u)
    |f a-f b'|≤4 * |D.stage.scale| * ∫ u, mass D i h (curve D i x u) ∂Lax641446.PrimaryScoreLaw.amplitude := by
  let g := fun u => mass D i h (curve D i x u)
  have reg : Regular g := (mass_regular D P i h mh).comp ((curve_m D i).comp ((measurable_const (a:=x)).prodMk measurable_id))
  have rg := reg.scale |D.stage.scale|
  have pos (u) : 0 ≤ |D.stage.scale| * g u := mul_nonneg (abs_nonneg _) (mass_nonneg ..)
  have invariant (a z) : hit D i (curve D i x a) z=hit D i x z := by
    unfold hit
    simp only [(Lax641446.SharedSlotPath.change D i x shared a).2.2,sample_curve]
  have db (u) := Lax641446.SharedSlotPath.derivative D i x shared h mh u
  obtain ⟨C,bd⟩ := rg.2
  have val := Lax641446.AmplitudeVariation.interval _ (fun u => |D.stage.scale| * g u) rg.1 pos C (fun u => (le_abs_self _).trans (bd u))
    (fun u => ⟨_,db u,?_⟩) a b' ha hb
  · simpa only [integral_const_mul,mul_assoc] using val
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro z _
    change |indicator (hit D i x z) * vector (M:=M) H h (D.pre.length+1) (curve D i x u) z| ≤ indicator (hit D i (curve D i x u) z) * |vector (M:=M) H h (D.pre.length+1) (curve D i x u) z|
    rw [abs_mul,invariant]
    cases hit D i x z <;> simp [indicator]

end
end Lax641446Proofs.AmplitudeVariation
