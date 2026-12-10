import Lax641446.PrimaryScoreLaw
import Lax641446Proofs.TruthSlots
import Mathlib.Tactic

namespace Lax641446Proofs.PrimaryScoreLaw

open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.DemandSlots Lax641446.TruthSlots Lax641446.PrimaryScoreLaw
open Lax641446.EntropyRounding MeasureTheory Set Filter
open scoped Classical
noncomputable section

instance amplitude_probability : IsProbabilityMeasure amplitude := by
  constructor
  simp only [amplitude, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  norm_num

theorem amplitude_support : ∀ᵐ a ∂amplitude, |a| ≤ 1 := by
  apply ae_add_measure_iff.mpr
  constructor
  · apply Measure.ae_smul_measure
    simp
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    exact abs_le.mpr ⟨hx.1.le,hx.2⟩

private theorem update_measurable {b : ℕ} (s : ℝ) : Measurable (@update b s) := by
  apply measurable_pi_lambda
  intro w
  have hi : Measurable (fun x : (Predicate b × ℝ) × Score b => indicator (x.1.1 w)) :=
    (measurable_of_finite indicator).comp ((measurable_pi_apply w).comp (measurable_fst.comp measurable_fst))
  exact ((measurable_pi_apply w).comp measurable_snd).add
    ((measurable_const.mul (measurable_snd.comp measurable_fst)).mul hi)

private theorem radius_nonneg (ss : List ℝ) : 0 ≤ radius ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => exact add_nonneg (abs_nonneg s) ih

/--
---
conclusion: Lax641446.PrimaryScoreLaw.probability
---
Each independent product has mass one, and adding a slot of scale
$s$ increases each absolute coordinate by at most $|s|$.
-/
theorem probability {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) :
    IsProbabilityMeasure (demand P ss) ∧ ∀ᵐ B ∂demand P ss, ∀ w, |B w| ≤ radius ss := by
  induction ss with
  | nil =>
    constructor
    · change IsProbabilityMeasure (Measure.dirac (0 : Score b))
      infer_instance
    · simp [demand,radius]
  | cons s ss ih =>
    have := ih.1
    let μ := (pmf P).toMeasure.prod amplitude
    have mup : IsProbabilityMeasure μ := inferInstance
    constructor
    · exact Measure.isProbabilityMeasure_map (update_measurable s).aemeasurable
    · apply (ae_map_iff (update_measurable s).aemeasurable ?_).2
      · have ha : ∀ᵐ z ∂μ, |z.2| ≤ 1 :=
          (Measure.quasiMeasurePreserving_snd (μ := (pmf P).toMeasure) (ν := amplitude)).ae amplitude_support
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := demand P ss)).ae ha,
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := demand P ss)).ae ih.2] with z hz hy
        intro w
        change |z.2 w + s*z.1.2*indicator (z.1.1 w)| ≤ |s| + radius ss
        calc
          _ ≤ |z.2 w| + |s*z.1.2*indicator (z.1.1 w)| := abs_add_le _ _
          _ ≤ radius ss + |s| := by
            apply add_le_add (hy w)
            cases z.1.1 w <;> simp [Lax641446.FiniteWeights.indicator,abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg s) hz
          _ = _ := add_comm _ _
      · rw [Set.ofPred_forall]
        exact MeasurableSet.iInter (fun w => measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply w)) measurable_const)

theorem amplitude_integral (f : ℝ → ℝ) (hi : IntegrableOn f (Ioc (-1:ℝ) 1)) :
    (∫ a, f a ∂amplitude) = (1/2)*f 0 + (1/4)*(∫ a in (-1 : ℝ)..1, f a) := by
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  rw [amplitude, integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4)]

theorem amplitude_average (f : ℝ → ℝ) (mf : Measurable f) (C : ℝ) (bound : ∀ a, |f a| ≤ C) :
    (∫ a, f a ∂amplitude) = (1/2)*f 0 + (1/4)*(∫ a in (-1 : ℝ)..1, f a) :=
  amplitude_integral f (Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall bound))

theorem pmf_average {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Law α) (f : α → ℝ) : (∫ a, f a ∂(pmf P).toMeasure) = mean P f := by
  rw [PMF.integral_eq_sum]
  simp only [pmf, PMF.ofFintype_apply, ENNReal.toReal_ofReal (P.nonnegative _), smul_eq_mul, mean]

/--
---
conclusion: Lax641446.PrimaryScoreLaw.integrate
---
Integrating the independent tail first leaves a scalar integral over
the new amplitude and a finite sum over the new predicate. The atom
at zero leaves the background score fixed.
-/
theorem integrate {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ)
    (mF : Measurable F) (c : ℝ) (hF : ∀ B, |F B| ≤ c) (B : Score b) :
    (∫ Y, F (B+Y) ∂demand P ss) = stack P ss F B := by
  induction ss generalizing B with
  | nil => simp [demand,stack]
  | cons s ss ih =>
    let tail := demand P ss
    have : IsProbabilityMeasure tail := (probability P ss).1
    let μ := (pmf P).toMeasure.prod amplitude
    let f (x : (Predicate b × ℝ) × Score b) := F (B+update s x)
    let H (z : Predicate b × ℝ) := ∫ Y, f (z,Y) ∂tail
    have mf : Measurable f := mF.comp (measurable_const.add (update_measurable s))
    have hf : Integrable f (μ.prod tail) :=
      Integrable.of_bound mf.aestronglyMeasurable c (Eventually.of_forall fun x => hF _)
    have mH : Measurable H := mf.stronglyMeasurable.integral_prod_right'.measurable
    have hH (z) : |H z| ≤ c := by
      simpa [H] using norm_integral_le_of_norm_le_const (μ := tail) (f := fun Y => f (z,Y))
        (C := c) (Eventually.of_forall fun _ => hF _)
    have eval (r : Predicate b) (a : ℝ) :
        H (r,a) = stack P ss F (fun w => B w+s*a*Lax641446.FiniteWeights.indicator (r w)) := by
      rw [← ih]
      apply integral_congr_ae
      filter_upwards with Y
      apply congrArg F
      funext w
      change B w + (Y w + s*a*_) = (B w + s*a*_) + Y w
      ring
    change (∫ Y, F (B+Y) ∂(μ.prod tail).map (update s)) = slot P s (stack P ss F) B
    have trans : Measurable (fun Y : Score b => F (B+Y)) := mF.comp (measurable_const.add measurable_id)
    rw [integral_map (update_measurable s).aemeasurable trans.aestronglyMeasurable]
    change (∫ z, f z ∂μ.prod tail) = _
    rw [integral_prod f hf]
    change (∫ z, H z ∂(pmf P).toMeasure.prod amplitude) = _
    rw [integral_prod H hf.integral_prod_left, pmf_average]
    have split (r : Predicate b) : (∫ a, H (r,a) ∂amplitude) =
        (1/2)*stack P ss F B + (1/4)*(∫ a in (-1:ℝ)..1,
          stack P ss F (fun w => B w+s*a*Lax641446.FiniteWeights.indicator (r w))) := by
      rw [amplitude_average (fun a => H (r,a)) (mH.comp (measurable_const.prodMk measurable_id)) c
        (fun a => hH (r,a))]
      simp only [eval,mul_zero,zero_mul,add_zero]
    simp only [split,Lax641446Proofs.PrefixLaws.mean_add,Lax641446Proofs.PrefixLaws.mean_const,
      Lax641446Proofs.PrefixLaws.mean_scale,slot]

private theorem average_local (p : ℝ) (ss : List ℝ) (f g : ℝ → ℝ) (x : ℝ)
    (eq : ∀ y, |y-x| ≤ radius ss → f y = g y) :
    average p ss f x = average p ss g x := by
  induction ss generalizing x with
  | nil => exact eq x (by simp [radius])
  | cons s ss ih =>
    have shift (a : ℝ) (ha : |a| ≤ 1) : average p ss f (x+s*a) = average p ss g (x+s*a) := by
      apply ih
      intro y hy
      apply eq
      change |y-x| ≤ |s|+radius ss
      calc
        _ = |(y-(x+s*a))+s*a| := by ring_nf
        _ ≤ |y-(x+s*a)|+|s*a| := abs_add_le _ _
        _ ≤ radius ss+|s| := add_le_add hy (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg s) ha)
        _ = _ := add_comm _ _
    have keep := shift 0 (by simp)
    simp only [mul_zero,add_zero] at keep
    have paths : (∫ a in (-1:ℝ)..1, average p ss f (x+s*a)) =
        (∫ a in (-1:ℝ)..1, average p ss g (x+s*a)) := by
      apply intervalIntegral.integral_congr
      intro a ha
      apply shift
      exact abs_le.mpr (by simpa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using ha)
    change (1-p/2)*average p ss f x + (p/4)*_ = (1-p/2)*average p ss g x + (p/4)*_
    rw [keep,paths]

/--
---
conclusion: Lax641446.PrimaryScoreLaw.expectation
---
Only values within the sum of the absolute slot scales can occur.
Truncating the observable there lets the same formula apply to locally
bounded functions, in particular the moments used at the truth witness.
-/
theorem expectation {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (w : Assignment b)
    (g : ℝ → ℝ) (mg : Measurable g) (bounded : BoundedOnIntervals g) :
    (∫ Y, g (Y w) ∂demand P ss) = stack P ss (fun B => g (B w)) 0 := by
  obtain ⟨C,hC⟩ := bounded (radius ss) (radius_nonneg ss)
  let G (x : ℝ) := if |x| ≤ radius ss then g x else 0
  have mG : Measurable G := mg.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
  have Cpos := (abs_nonneg _).trans (hC 0 (by simpa using radius_nonneg ss))
  have hG (x : ℝ) : |G x| ≤ C := by
    dsimp only [G]
    split <;> first | exact hC _ ‹_› | simpa using Cpos
  calc
    _ = ∫ Y, G (Y w) ∂demand P ss := by
      apply integral_congr_ae
      filter_upwards [(probability P ss).2] with Y hY
      simp [G,hY w]
    _ = stack P ss (fun B => G (B w)) 0 := by
      simpa using integrate P ss (fun Y => G (Y w)) (mG.comp (measurable_pi_apply w)) C (fun Y => hG _) 0
    _ = _ := by
      rw [Lax641446Proofs.TruthSlots.evaluate_stack,Lax641446Proofs.TruthSlots.evaluate_stack]
      apply average_local
      intro y hy
      change |y-0| ≤ radius ss at hy
      rw [sub_zero] at hy
      exact if_pos hy

end
end Lax641446Proofs.PrimaryScoreLaw
