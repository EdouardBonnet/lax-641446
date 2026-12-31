import Lax641446.CellSmoothing
import Lax641446Proofs.ScoreSmoothing
import Mathlib.Tactic

namespace Lax641446Proofs.CellSmoothing
open MeasureTheory Set Filter Lax641446.ScoreSmoothing Lax641446.CellSmoothing
open scoped Convolution Classical
noncomputable section

private theorem density_pos (ξ : ℝ) (pos : 0 < ξ) (t : ℝ) : 0 ≤ density ξ t := by unfold density; positivity

private theorem joint (n : ℕ) (ξ : ℝ) (pos : 0 < ξ) : ContDiff ℝ 1 (Lax641446.CellSmoothing.kernel n ξ) ∧
    HasCompactSupport (Lax641446.CellSmoothing.kernel n ξ) := by
  obtain ⟨cd,compact,_⟩ := Lax641446.ScoreSmoothing.kernel ξ pos
  constructor
  · exact contDiff_prod fun i _ => cd.comp (contDiff_apply ℝ ℝ i)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi (fun _ : Fin n => compact)) ?_
    intro v hv
    apply mem_univ_pi.mpr
    intro i
    apply subset_closure
    intro zero
    exact hv (Finset.prod_eq_zero (Finset.mem_univ i) zero)

private theorem axis_prob (ξ : ℝ) (pos : 0 < ξ) : IsProbabilityMeasure (axis ξ) := by
  obtain ⟨cd,compact,_,total,_⟩ := Lax641446.ScoreSmoothing.kernel ξ pos
  constructor
  rw [axis,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
    (cd.continuous.integrable_of_hasCompactSupport compact) (Eventually.of_forall (density_pos ξ pos)),total,ENNReal.ofReal_one]

private theorem axis_support (ξ : ℝ) (pos : 0 < ξ) : ∀ᵐ a ∂axis ξ, |a| ≤ ξ := by
  have ms : MeasurableSet {a : ℝ | ¬|a| ≤ ξ} := (measurableSet_le continuous_abs.measurable (measurable_const (a := ξ))).compl
  rw [ae_iff,axis,withDensity_apply _ ms]
  apply setLIntegral_eq_zero ms
  intro x hx
  have less : ξ < |x| := lt_of_not_ge hx
  have hs : ξ^2 ≤ x^2 := by simpa only [sq_abs] using pow_le_pow_left₀ pos.le less.le 2
  have hq : 1-x^2/ξ^2 ≤ 0 := sub_nonpos.mpr ((one_le_div (sq_pos_of_pos pos)).mpr hs)
  simp [density,max_eq_right hq]

/--
---
conclusion: Lax641446.CellSmoothing.product
---
Integrate the product density on measurable coordinate rectangles.
Fubini factors this integral into the independent one-dimensional
laws. Each coordinate is supported on the prescribed interval.
-/
theorem product (n : ℕ) (ξ : ℝ) (pos : 0 < ξ) : IsProbabilityMeasure (law n ξ) ∧
    law n ξ = volume.withDensity (fun v => ENNReal.ofReal (Lax641446.CellSmoothing.kernel n ξ v)) ∧
    ∀ᵐ v ∂law n ξ, ∀ i, |v i| ≤ ξ := by
  have prob := axis_prob ξ pos
  have cd := joint n ξ pos
  have ik := cd.1.continuous.integrable_of_hasCompactSupport (μ := volume) cd.2
  let K := Lax641446.CellSmoothing.kernel n ξ
  have nonneg v : 0 ≤ K v := Finset.prod_nonneg fun _ _ => density_pos ξ pos _
  constructor
  · unfold law; infer_instance
  constructor
  · apply Measure.pi_eq
    intro E mE
    have im := (Lax641446.ScoreSmoothing.kernel ξ pos).1.continuous.integrable_of_hasCompactSupport
      (μ := volume) (Lax641446.ScoreSmoothing.kernel ξ pos).2.1
    have factor i : axis ξ (E i) = ENNReal.ofReal (∫ a in E i, density ξ a) := by
      rw [axis,withDensity_apply _ (mE i),←ofReal_integral_eq_lintegral_ofReal im.restrict
        (Eventually.of_forall (density_pos ξ pos))]
    rw [withDensity_apply _ (MeasurableSet.univ_pi mE),←ofReal_integral_eq_lintegral_ofReal ik.restrict
      (Eventually.of_forall nonneg)]
    simp only [factor]
    rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (density_pos ξ pos))]
    apply congrArg ENNReal.ofReal
    change (∫ v, K v ∂(volume : Measure (Vec n)).restrict (univ.pi E)) = _
    rw [volume_pi,Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun _ : Fin n => density ξ)
  · apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => axis ξ) i).quasiMeasurePreserving.ae (axis_support ξ pos)

/--
---
conclusion: Lax641446.CellSmoothing.regular
---
The product density is even, compactly supported and continuously
differentiable. Convolution differentiates this density and needs only
local integrability of the lookup, supplied by boundedness.
-/
theorem regular {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (F : Vec n → ℝ) (mf : Measurable F)
    (C : ℝ) (cap : ∀ v, |F v| ≤ C) : ContDiff ℝ 1 (smoothed ξ F) := by
  let K := Lax641446.CellSmoothing.kernel n ξ
  have cd := joint n ξ pos
  have nn v : 0 ≤ K v := Finset.prod_nonneg fun _ _ => density_pos ξ pos _
  have even (v : Vec n) : K (-v) = K v := by simp [K,Lax641446.CellSmoothing.kernel,density]
  have localF : LocallyIntegrable F volume := by
    apply locallyIntegrable_iff.mpr
    intro S hS
    have : IsFiniteMeasure ((volume : Measure (Vec n)).restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
    exact Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall cap)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have eq : smoothed ξ F = K ⋆[L,volume] F := by
    funext u
    have meas : Measurable (fun v : Vec n => ENNReal.ofReal (K v)) := ENNReal.measurable_ofReal.comp cd.1.continuous.measurable
    rw [smoothed,(Lax641446.CellSmoothing.product n ξ pos).2.1]
    change (∫ v, F (u+v) ∂volume.withDensity (fun v => ENNReal.ofReal (K v))) = _
    rw [integral_withDensity_eq_integral_toReal_smul meas (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    change (∫ v, (ENNReal.ofReal (K v)).toReal*F (u+v)) = ∫ v, K v*F (u-v)
    simp only [ENNReal.toReal_ofReal (nn _)]
    simpa only [even,sub_neg_eq_add] using integral_neg_eq_self (fun v => K v*F (u-v)) volume
  rw [eq]
  exact cd.2.contDiff_convolution_left L cd.1 localF

/--
---
conclusion: Lax641446.CellSmoothing.path
---
Differentiate the affine shift in the finite space of cell values.
Expand its velocity in the coordinate basis and apply the linear
derivative of the jointly smoothed lookup.
-/
theorem path {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (F : Vec n → ℝ) (mf : Measurable F)
    (C : ℝ) (cap : ∀ v, |F v| ≤ C) (u v : Vec n) (t : ℝ) :
    HasDerivAt (fun a : ℝ => smoothed ξ F (u+a • v)) (∑ i, v i * gradient ξ F (u+t • v) i) t := by
  have cd := Lax641446.CellSmoothing.regular ξ pos F mf C cap
  have line : HasDerivAt (fun a : ℝ => u+a • v) v t := by simpa using ((hasDerivAt_id t).smul_const v).const_add u
  have der := (cd.differentiable (by norm_num) (u+t • v)).hasFDerivAt.comp_hasDerivAt t line
  apply der.congr_deriv
  let D := fderiv ℝ (smoothed ξ F) (u+t • v)
  change D v = ∑ i, v i*D (Pi.single i 1)
  calc
    _ = D (∑ i, v i • Pi.single i 1) := congrArg D (pi_eq_sum_univ' v)
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

theorem insert_m {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun z : ℝ × Vec n => i.insertNth (α := fun _ => ℝ) z.1 z.2) := by
  apply measurable_pi_lambda
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simpa only [Fin.insertNth_apply_same] using (measurable_fst : Measurable (@Prod.fst ℝ (Vec n)))
  · simp only [Fin.insertNth_apply_succAbove]
    fun_prop

private theorem separated {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (F : Vec (n+1) → ℝ)
    (mf : Measurable F) (C : ℝ) (cap : ∀ v, |F v| ≤ C) (u : Vec (n+1)) (i : Fin (n+1)) (t : ℝ) :
    smoothed ξ F (u+t • Pi.single i 1) = smooth ξ (slice ξ i u F) t := by
  have prob := axis_prob ξ pos
  have lawPr := (Lax641446.CellSmoothing.product n ξ pos).1
  let v := u+t • Pi.single i 1
  have move (a : ℝ) (y : Vec n) : v+i.insertNth a y = u+i.insertNth (t+a) y := by
    funext j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simp [v,add_assoc]
    · simp [v,Fin.succAbove_ne]
  let g (z : ℝ × Vec n) : ℝ := F (v+i.insertNth z.1 z.2)
  have mg : Measurable g := mf.comp (measurable_const.add (insert_m i))
  have ig : Integrable g ((axis ξ).prod (law n ξ)) := .of_bound mg.aestronglyMeasurable C
    (Eventually.of_forall (fun _ => cap _))
  have swap := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => axis ξ) i).symm
  calc
    _ = ∫ z : ℝ × Vec n, g z ∂(axis ξ).prod (law n ξ) := by
      simpa only [smoothed,v,law,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,g] using (swap.integral_comp' (fun z => F (v+z))).symm
    _ = ∫ a, slice ξ i u F (t+a) ∂axis ξ := by
      rw [integral_prod g ig]
      simp only [g,move,slice]
    _ = _ := by
      have md : Measurable (fun a => ENNReal.ofReal (density ξ a)) :=
        ENNReal.measurable_ofReal.comp (Lax641446.ScoreSmoothing.kernel ξ pos).1.continuous.measurable
      rw [axis,integral_withDensity_eq_integral_toReal_smul md (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      simp only [ENNReal.toReal_ofReal (density_pos ξ pos _),smul_eq_mul,smooth]

/--
---
conclusion: Lax641446.CellSmoothing.coordinate
---
Disintegrate the product along the chosen coordinate. Its restriction
to that coordinate is the scalar convolution of the lookup averaged
over all other cell shifts. Pair opposite endpoints and move the
absolute value inside that common background integral.
-/
theorem coordinate {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (F : Vec (n+1) → ℝ) (mf : Measurable F)
    (C : ℝ) (cap : ∀ v, |F v| ≤ C) (u : Vec (n+1)) (i : Fin (n+1)) :
    gradient ξ F u i = (∫ a in 0..ξ, -densitySlope ξ a * (slice ξ i u F a - slice ξ i u F (-a))) ∧
    |gradient ξ F u i| ≤ raw ξ i u F := by
  have prob := (Lax641446.CellSmoothing.product n ξ pos).1
  let R (a : ℝ) (y : Vec n) := F (u+i.insertNth a y)
  have mR : Measurable (fun z : ℝ × Vec n => R z.1 z.2) := mf.comp (measurable_const.add (insert_m i))
  have ir (a : ℝ) : Integrable (R a) (law n ξ) := .of_bound ((mR.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) C (Eventually.of_forall fun _ => cap _)
  let S := slice ξ i u F
  have mS : Measurable S := mR.stronglyMeasurable.integral_prod_right'.measurable
  have bd (a : ℝ) : |S a| ≤ C := by
    simpa [S,slice,R] using (norm_integral_le_of_norm_le_const
      (μ := law n ξ) (f := R a) (C := C) (Eventually.of_forall fun _ => cap _))
  have hl : LocallyIntegrable S volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact Integrable.of_bound mS.aestronglyMeasurable C (Eventually.of_forall bd)
  have vector := Lax641446.CellSmoothing.path ξ pos F mf C cap u (Pi.single i 1) 0
  have grad : HasDerivAt (smooth ξ S) (gradient ξ F u i) 0 := by
    have line (t : ℝ) := separated ξ pos F mf C cap u i t
    simpa only [funext line,zero_smul,add_zero,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,S] using vector
  have scalar := Lax641446.ScoreSmoothing.endpoints ξ pos S hl 0
  refine ⟨by simpa [S] using grad.unique scalar,?_⟩
  let D (a : ℝ) (y : Vec n) := R a y-R (-a) y
  let G (a : ℝ) := ∫ y, |D a y| ∂law n ξ
  have neg : Measurable (fun z : ℝ × Vec n => (-z.1,z.2)) := measurable_fst.neg.prodMk measurable_snd
  have mD : Measurable (fun z : ℝ × Vec n => D z.1 z.2) := mR.sub (mR.comp neg)
  have mG : Measurable G := (continuous_abs.measurable.comp mD).stronglyMeasurable.integral_prod_right'.measurable
  have bg (a) : |G a| ≤ C+C := by
    apply (norm_integral_le_of_norm_le_const (μ := law n ξ) (f := fun y => |D a y|) (C := C+C) ?_).trans (by simp)
    filter_upwards with y
    simpa [Real.norm_eq_abs] using (abs_sub _ _).trans (add_le_add (cap (u+i.insertNth a y)) (cap (u+i.insertNth (-a) y)))
  have comparison (a) : |S a-S (-a)| ≤ G a := by
    change |(∫ y, R a y ∂law n ξ)-(∫ y, R (-a) y ∂law n ξ)| ≤ _
    rw [←integral_sub (ir a) (ir (-a))]
    exact abs_integral_le_integral_abs
  have bound_interval {g : ℝ → ℝ} (m : Measurable g) (bound : ∀ a, |g a| ≤ C+C) : IntervalIntegrable g volume 0 ξ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pos.le]
    exact Integrable.of_bound m.aestronglyMeasurable (C+C) (Eventually.of_forall bound)
  have cs : Continuous (fun a => -densitySlope ξ a) := by unfold densitySlope; fun_prop
  have lhs := bound_interval (continuous_abs.measurable.comp (mS.sub (mS.comp measurable_neg))) (fun a =>
    (abs_abs _).le.trans ((abs_sub _ _).trans (add_le_add (bd a) (bd (-a)))))
  have rhs := bound_interval mG bg
  rw [←grad.deriv]
  apply (Lax641446.ScoreSmoothing.variation ξ pos S hl 0).trans
  simp only [endpointCost,zero_add,zero_sub,raw]
  apply intervalIntegral.integral_mono_on pos.le (lhs.continuousOn_mul cs.continuousOn) (rhs.continuousOn_mul cs.continuousOn)
  intro a ha
  apply mul_le_mul_of_nonneg_left (comparison a)
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ha.1) (le_max_right ..))

/--
---
conclusion: Lax641446.CellSmoothing.truth
---
At a witness, shifting its own cell gives endpoint distance twice the
positive shift. Shifting any other cell leaves its coordinate unchanged.
The one-dimensional kernel moment gives exactly one unit of cost.
-/
theorem truth {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (i j : Fin (n+1)) (u : Vec (n+1)) (c : ℝ) :
    raw ξ i u (fun v => c+v j) = if i=j then 1 else 0 := by
  have prob := (Lax641446.CellSmoothing.product n ξ pos).1
  by_cases eq : i=j
  · subst j
    rw [if_pos rfl,raw]
    simp only [Pi.add_apply,Fin.insertNth_apply_same]
    have val (a : ℝ) : |(c+(u i+a))-(c+(u i+-a))| = |2*a| := by congr 1; ring
    simp only [val,integral_const]
    have moment := (Lax641446.ScoreSmoothing.kernel ξ pos).2.2.2.2.2
    apply Eq.trans _ moment
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le pos.le] at ha
    simp [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha.1)]
    ring
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm eq)
    subst j
    simp [raw,Fin.insertNth_apply_succAbove,i.ne_succAbove k]

end
end Lax641446Proofs.CellSmoothing
