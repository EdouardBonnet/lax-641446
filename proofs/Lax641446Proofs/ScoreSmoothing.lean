import Lax641446.ScoreSmoothing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreSmoothing
open Lax641446.ScoreSmoothing MeasureTheory Set Filter
open scoped Topology Convolution
noncomputable section

private lemma posSquare (x : ℝ) : HasDerivAt (fun u : ℝ => (max u 0)^2) (2*max x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu; simp [max_eq_right hu.le]
  · simp only [max_self,mul_zero]
    have left : HasDerivWithinAt (fun u : ℝ => (max u 0)^2) 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr_of_mem (fun u hu => by change u ≤ 0 at hu; simp [max_eq_right hu]) (by simp)
    have sq : HasDerivAt (fun u : ℝ => u^2) 0 0 := by simpa using (hasDerivAt_pow (n:=2) (0:ℝ))
    have right : HasDerivWithinAt (fun u : ℝ => (max u 0)^2) 0 (Ici 0) 0 :=
      sq.hasDerivWithinAt.congr_of_mem (fun u hu => by change 0 ≤ u at hu; rw [max_eq_left hu]) (by simp)
    apply hasDerivWithinAt_univ.mp; simpa using left.union right
  · rw [max_eq_left h.le]
    apply (by simpa using (hasDerivAt_pow (n:=2) x) : HasDerivAt (fun u : ℝ => u^2) (2*x) x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu; rw [max_eq_left hu.le]

private lemma derivative (ξ x : ℝ) (pos : 0<ξ) : HasDerivAt (density ξ) (densitySlope ξ x) x := by
  let g (b : ℝ) := 1-b^2/ξ^2
  have inner : HasDerivAt g (-(2*x/ξ^2)) x := by
    simpa [g] using ((hasDerivAt_pow (n:=2) x).div_const (ξ^2)).const_sub 1
  apply (((posSquare (g x)).comp x inner).const_mul (15/(16*ξ))).congr_deriv
  dsimp [densitySlope,g]; field_simp; ring

private lemma inside {ξ x : ℝ} (pos : 0<ξ) (h : x∈Icc (-ξ) ξ) : 0≤1-x^2/ξ^2 := by
  have hsq : x^2≤ξ^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) pos.le).mpr (abs_le.mpr h)
  exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos pos)).mpr hsq)

private lemma outside {ξ x : ℝ} (pos : 0<ξ) (h : x∉Icc (-ξ) ξ) : 1-x^2/ξ^2≤0 := by
  have one : ξ < |x| := lt_of_not_ge (fun hs => h (abs_le.mp hs))
  have sq : ξ^2≤x^2 := by simpa using (sq_le_sq₀ pos.le (abs_nonneg x)).mpr one.le
  exact sub_nonpos.mpr ((one_le_div (sq_pos_of_pos pos)).mpr sq)

private lemma onSupport {ξ : ℝ} (pos : 0<ξ) {f : ℝ → ℝ} (h : ∀ b, b∉Icc (-ξ) ξ → f b=0) :
    (∫ b, f b)=∫ b in (-ξ)..ξ, f b := by
  rw [intervalIntegral.integral_of_le (by linarith) ,←integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

private lemma reflect_interval (f : ℝ → ℝ) (ξ : ℝ) (p : 0<ξ) (hi : IntervalIntegrable f volume (-ξ) ξ) :
    (∫ b in -ξ..ξ, f b)=∫ b in 0..ξ, f (-b)+f b := by
  have l := hi.mono_set (show uIcc (-ξ) 0⊆uIcc (-ξ) ξ by rw [uIcc_of_le (by linarith),uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right p.le)
  have r := hi.mono_set (show uIcc 0 ξ⊆uIcc (-ξ) ξ by rw [uIcc_of_le p.le,uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))
  have neg : IntervalIntegrable (fun b => f (-b)) volume 0 ξ := by simpa using ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp l.symm)
  rw [intervalIntegral.integral_add neg r, intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_add_adjacent_intervals l r]

/--
---
conclusion: Lax641446.ScoreSmoothing.kernel
---
The squared positive part has derivative zero at the support boundary,
so the truncated quartic has a continuous derivative there. Integrate
its polynomial formula on its support. On the positive half its slope
is nonpositive, and on the negative half the slope is odd.
-/
theorem kernel (ξ : ℝ) (pos : 0<ξ) :
    ContDiff ℝ 1 (density ξ) ∧ HasCompactSupport (density ξ) ∧ (∀ x, HasDerivAt (density ξ) (densitySlope ξ x) x) ∧
    (∫ b, density ξ b)=1 ∧ (∫ b, |densitySlope ξ b|)=15/(8*ξ) ∧ (∫ b in 0..ξ, 2*b*(-densitySlope ξ b))=1 := by
  have der := fun x => derivative ξ x pos
  have cont : Continuous (densitySlope ξ) := by unfold densitySlope; fun_prop
  have outside0 (x : ℝ) (hx : x∉Icc (-ξ) ξ) : density ξ x=0 := by simp [density,max_eq_right (outside pos hx)]
  have cd : ContDiff ℝ 1 (density ξ) := contDiff_one_iff_deriv.mpr ⟨fun x => (der x).differentiableAt,by
    rw [show deriv (density ξ)=densitySlope ξ from funext (fun x => (der x).deriv)]; exact cont⟩
  have compact : HasCompactSupport (density ξ) := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => by by_contra outside; exact hx (outside0 x outside))
  refine ⟨cd,compact,der,?_,?_,?_⟩
  · rw [onSupport pos outside0]
    let A (x : ℝ) := 15/(16*ξ)*(x-2*x^3/(3*ξ^2)+x^5/(5*ξ^4))
    have diff (x : ℝ) (hx : x∈uIcc (-ξ) ξ) : HasDerivAt A (density ξ x) x := by
      rw [uIcc_of_le (by linarith)] at hx
      have dh := (((hasDerivAt_id x).sub (((hasDerivAt_pow (n:=3) x).const_mul 2).div_const (3*ξ^2))).add
        ((hasDerivAt_pow (n:=5) x).div_const (5*ξ^4))).const_mul (15/(16*ξ))
      apply dh.congr_deriv
      simp only [density,max_eq_left (inside pos hx)]
      field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt diff (cd.continuous.intervalIntegrable ..)]
    dsimp [A]; field_simp; ring
  · rw [onSupport pos (fun b h => by simp [densitySlope,max_eq_right (outside pos h)]),
        reflect_interval _ _ pos (cont.abs.intervalIntegrable ..)]
    have eq : (∫ b in 0..ξ, |densitySlope ξ (-b)|+|densitySlope ξ b|)=∫ b in 0..ξ, -(2:ℝ)*densitySlope ξ b := by
      apply intervalIntegral.integral_congr
      intro b hb; rw [uIcc_of_le pos.le] at hb
      have sign : densitySlope ξ b≤0 := by dsimp [densitySlope]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hb.1) (le_max_right ..)
      have odd : densitySlope ξ (-b)= -densitySlope ξ b := by simp [densitySlope]
      change |densitySlope ξ (-b)| + |densitySlope ξ b| = -2*densitySlope ξ b
      rw [odd,abs_neg,abs_of_nonpos sign]; ring
    rw [eq]
    have prim (b : ℝ) (_ : b∈uIcc 0 ξ) : HasDerivAt (fun x => -2*density ξ x) (-2*densitySlope ξ b) b := (der b).const_mul _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt prim ((continuous_const.mul cont).intervalIntegrable ..)]
    simp [density,div_self (pow_ne_zero 2 pos.ne'),max_self]; ring
  · let A (x : ℝ) := 15/(2*ξ^3)*(x^3/3-x^5/(5*ξ^2))
    have diff (x : ℝ) (hx : x∈uIcc 0 ξ) : HasDerivAt A (2*x*(-densitySlope ξ x)) x := by
      rw [uIcc_of_le pos.le] at hx
      have dh := (((hasDerivAt_pow (n:=3) x).div_const 3).sub ((hasDerivAt_pow (n:=5) x).div_const (5*ξ^2))).const_mul (15/(2*ξ^3))
      apply dh.congr_deriv
      simp only [densitySlope, max_eq_left (inside pos ⟨by linarith [hx.1],hx.2⟩)]
      field_simp; ring
    have ci : Continuous (fun x => 2*x*(-densitySlope ξ x)) := (continuous_const.mul continuous_id).mul cont.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt diff (ci.intervalIntegrable ..)]
    dsimp [A]; field_simp; ring

/--
---
conclusion: Lax641446.ScoreSmoothing.endpoints
---
Differentiate the convolution on the compactly supported factor. The
density is even and its derivative is odd. Splitting the derivative
integral at zero gives the common signed comparison of opposite
endpoint values for a locally integrable lookup.
-/
theorem endpoints (ξ : ℝ) (pos : 0<ξ) (h : ℝ → ℝ) (localInt : LocallyIntegrable h volume)
    (x : ℝ) : HasDerivAt (smooth ξ h)
    (∫ b in 0..ξ, -densitySlope ξ b*(h (x+b)-h (x-b))) x := by
  obtain ⟨cd,compact,der,_,_,_⟩ := Lax641446Proofs.ScoreSmoothing.kernel ξ pos
  let L := ContinuousLinearMap.mul ℝ ℝ
  have eq : smooth ξ h = density ξ ⋆[L,volume] h := by
    funext x; change (∫ b, density ξ b*h (x+b))=∫ b, density ξ b*h (x-b)
    have q := integral_neg_eq_self (μ:=volume) (fun b : ℝ => density ξ b * h (x-b))
    simpa [density,sub_neg_eq_add] using q
  rw [eq]
  apply (compact.hasDerivAt_convolution_left L cd localInt x).congr_deriv
  rw [show deriv (density ξ)=densitySlope ξ from funext (fun b => (der b).deriv)]
  let v (b : ℝ) := densitySlope ξ b*h (x-b)
  change (∫ b, v b)=_
  have hs : HasCompactSupport (densitySlope ξ) := by
    rw [←show deriv (density ξ)=densitySlope ξ from funext (fun b => (der b).deriv)]
    exact compact.deriv
  have cslope : Continuous (densitySlope ξ) := by unfold densitySlope; fun_prop
  have hi : Integrable v := hs.convolutionExists_left L cslope localInt x
  rw [onSupport pos (fun b hb => by simp [v,densitySlope,max_eq_right (outside pos hb)]),
      reflect_interval _ _ pos hi.intervalIntegrable]
  apply intervalIntegral.integral_congr; intro y _
  dsimp only [v]
  have odd : densitySlope ξ (-y)= -densitySlope ξ y := by simp [densitySlope]
  rw [odd,sub_neg_eq_add]; ring

/--
---
conclusion: Lax641446.ScoreSmoothing.variation
---
The derivative has the signed endpoint representation. The positive-half
derivative weight is nonnegative, so the integral triangle inequality
bounds its magnitude by the comparison with absolute endpoint costs.
-/
theorem variation (ξ : ℝ) (pos : 0 < ξ) (h : ℝ → ℝ) (localInt : LocallyIntegrable h volume) (x : ℝ) :
    |deriv (smooth ξ h) x| ≤ endpointCost ξ h x := by
  rw [(Lax641446Proofs.ScoreSmoothing.endpoints ξ pos h localInt x).deriv]
  refine (intervalIntegral.abs_integral_le_integral_abs pos.le).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le pos.le] at hb
  have nonpos : densitySlope ξ b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hb.1) (le_max_right ..)
  exact (abs_mul ..).trans (by rw [abs_of_nonneg (neg_nonneg.mpr nonpos)])

/--
---
conclusion: Lax641446.ScoreSmoothing.truth
---
At the selected truth coordinate the endpoint distance is twice the
positive displacement. Every other coordinate stays constant.
-/
theorem truth (ξ : ℝ) (pos : 0 < ξ) (z : ℝ) : endpointCost ξ (fun y => y) z = 1 ∧
    ∀ c : ℝ, endpointCost ξ (fun _ => c) z = 0 := by
  refine ⟨?_,fun c => by simp [endpointCost]⟩
  refine Eq.trans ?_ (Lax641446Proofs.ScoreSmoothing.kernel ξ pos).2.2.2.2.2
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le pos.le] at hb
  change -densitySlope ξ b * |z+b-(z-b)| = 2*b*(-densitySlope ξ b)
  rw [show z+b-(z-b)=2*b by ring, abs_of_nonneg (by linarith [hb.1] : 0 ≤ 2*b)]
  ring

end
end Lax641446Proofs.ScoreSmoothing
