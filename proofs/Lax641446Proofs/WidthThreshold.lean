import Lax641446.WidthThreshold
import Lax641446Proofs.FourCalibration
import Lax641446Proofs.FiniteWeights
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Lax641446Proofs.WidthThreshold

open Lax641446.ExteriorSelection Lax641446.FiniteWeights Lax641446.EntropyRounding
open Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.WidthThreshold
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration MeasureTheory
open Set (Ioc mem_Ioc inter_subset_right)
open scoped Classical BigOperators
noncomputable section

def cut {α : Type} (f : α → ℝ) (t : ℝ) (a : α) := decide (t ≤ f a)

theorem sweep {α ι : Type} [Fintype α] [Fintype ι] (P : ι → Law (α × α))
    (f : α → ℝ) (l u : ℝ) (hu : l < u) :
    ∃ t ∈ Ioc l u, ∑ j, violations (P j) (cut f t) ≤ (∑ j, downward (P j) f)/(u-l) := by
  let candidates := Finset.univ.filter fun W : α → Bool => ∃ t ∈ Ioc l u, cut f t = W
  have mem (t : ℝ) (ht : t ∈ Ioc l u) : cut f t ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,rfl⟩
  let cost (W : α → Bool) := ∑ j, violations (P j) W
  obtain ⟨W,hw,least⟩ := candidates.exists_min_image cost ⟨_,mem u ⟨hu,le_rfl⟩⟩
  obtain ⟨w,hw',rfl⟩ := (Finset.mem_filter.mp hw).2
  let entry (j : ι) (e : α × α) := (Ioc (f e.2) (f e.1)).indicator (fun _ => (P j).weight e)
  have each (j e) : IntegrableOn (entry j e) (Ioc l u) volume :=
    (integrableOn_const (μ:=volume) (s:=Ioc l u) (C:=(P j).weight e) (by simp [Real.volume_Ioc])).indicator measurableSet_Ioc
  have area (j e) : (∫ t in Ioc l u, entry j e t) ≤ (P j).weight e*max (f e.1-f e.2) 0 := by
    unfold entry
    rw [setIntegral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ ((P j).nonnegative e)
    exact (measureReal_mono (μ:=volume) (inter_subset_right (s:=Ioc l u) (t:=Ioc (f e.2) (f e.1))) (by simp [Real.volume_Ioc])).trans_eq Real.volume_real_Ioc
  have row (j) : IntegrableOn (fun t => ∑ e, entry j e t) (Ioc l u) volume :=
    integrable_finsetSum _ fun e _ => each j e
  have value (t : ℝ) : cost (cut f t) = ∑ j, ∑ e, entry j e t := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases h : t ≤ f e.1 <;> by_cases h' : t ≤ f e.2 <;>
      simp [entry,cut,indicator,mem_Ioc,h,h',not_lt.mpr,lt_of_not_ge]
  have low := setIntegral_mono_on
    (integrableOn_const (μ:=volume) (s:=Ioc l u) (C:=cost (cut f w)) (by simp [Real.volume_Ioc]))
    (integrable_finsetSum _ fun j _ => row j) measurableSet_Ioc
    (fun t ht => (least _ (mem t ht)).trans_eq (value t))
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hu.le,smul_eq_mul,integral_finsetSum _ (fun j _ => row j)] at low
  simp_rw [integral_finsetSum _ (fun e _ => each _ e)] at low
  refine ⟨w,hw',(le_div_iff₀ (sub_pos.mpr hu)).mpr ?_⟩
  rw [mul_comm]
  exact low.trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun e _ => area j e)

theorem vertical_iid {b : ℕ} (M : Tests b) (W : Response b) :
    mean (vertical M none) (fun r => indicator (W r)) = M.iid W := by
  rw [vertical,productLaw,mean_map]; rfl

theorem vertical_pattern {b : ℕ} (M : Tests b) (s) (W : Response b) :
    mean (vertical M (some s)) (fun r => indicator (W r)) = M.pattern s W := by
  rw [vertical,mean_map]; rfl

theorem order_cost {b : ℕ} (M : Tests b) (j : Ordered M) (W : Response b) :
    violations (ordered M j) W = M.violation j.1 j.2 W := by
  rw [violations,ordered,mean_map,mean_joint]; rfl

theorem downward_nonneg {α : Type} [Fintype α] (P : Law (α × α)) (f : α → ℝ) : 0 ≤ downward P f :=
  mean_nonneg P (fun _ => le_max_right _ _)

theorem violation_nonneg {α : Type} [Fintype α] (P : Law (α × α)) (W : α → Bool) : 0 ≤ violations P W :=
  mean_nonneg P (fun _ => Lax641446Proofs.FiniteWeights.indicator_nonneg _)

theorem target_nonneg {b : ℕ} (M : Tests b) (s : Vertical M) : 0 ≤ Lax641446.WidthThreshold.target M s := by
  cases s with
  | none => exact pow_nonneg M.honest_pos.le _
  | some s => exact Finset.prod_nonneg (s:=Finset.univ) fun i _ => (M.system.range (s i)).1

abbrev originalSignal {b : ℕ} {M : Tests b} {T ν : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (D : Data M T ν Ω) (z : Ω) := if D.v z ≤ M.bound then mean (vertical M none)
      (fun r => ∫ a, indicator (decide (D.γ ≤ |D.g z r a|)) ∂D.amplitude) else 0

abbrev excess {b : ℕ} {M : Tests b} {T ν : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (D : Data M T ν Ω) (z : Ω) := mean (vertical M none)
      (fun r => ∫ a, max (|D.g z r a|-D.width z r) 0 ∂D.amplitude)

abbrev totalError {b : ℕ} {M : Tests b} {T ν : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (D : Data M T ν Ω) (z : Ω) := (4/D.γ)*
      ((∑ s, D.vertical_error s z)+∑ j, downward (ordered M j) (D.width z))

theorem level_indicator {γ x t : ℝ} (hγ : 0 < γ) (hl : γ/4 < t) :
    indicator (decide (t ≤ x)) ≤ (4/γ)*|x| := by
  by_cases hit : t ≤ x
  · simp only [hit,decide_true,indicator,ite_true]
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
    linarith [le_abs_self x]
  · simp [hit,indicator]; positivity

theorem amplitude_indicator {γ x g t : ℝ} (hγ : 0 < γ) (ht : t ≤ γ/2) :
    indicator (decide (γ ≤ |g|)) ≤ indicator (decide (t ≤ x)) + (2/γ)*max (|g|-x) 0 := by
  have positive : 0 ≤ (2/γ)*max (|g|-x) 0 := mul_nonneg (by positivity) (le_max_right _ _)
  by_cases high : γ ≤ |g|
  · by_cases hit : t ≤ x
    · simpa only [high,hit,decide_true,indicator,ite_true] using
        (le_add_of_nonneg_right positive : (1:ℝ) ≤ 1+_)
    · simp only [high,hit,decide_true,decide_false,indicator,ite_true,Bool.false_eq_true,ite_false,zero_add]
      rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
      linarith [le_max_left (|g|-x) 0]
  · simp only [high,decide_false,show indicator false=0 from rfl]
    exact add_nonneg (Lax641446Proofs.FiniteWeights.indicator_nonneg _) positive

variable {b : ℕ} {M : Tests b} {T ν : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem preserve_signal (D : Data M T ν Ω) (z : Ω) (t : ℝ) (ht : t ≤ D.γ/2) :
    originalSignal D z - (2/D.γ)*excess D z ≤ if D.v z ≤ M.bound then M.iid (cut (D.width z) t) else 0 := by
  let := D.amplitude_probability
  have pos : 0 < D.γ := D.gamma_pos
  have lossNonneg : 0 ≤ excess D z := mean_nonneg _ fun r => integral_nonneg fun _ => le_max_right _ _
  by_cases bounded : D.v z ≤ M.bound
  · simp only [originalSignal,bounded,ite_true]
    rw [← vertical_iid,sub_le_iff_le_add,← mean_scale,← mean_add]
    apply mean_mono
    intro r
    let hit := fun a : ℝ => indicator (decide (D.γ ≤ |D.g z r a|))
    have signal_int : Integrable hit D.amplitude := by
      have eq : hit = {a : ℝ | D.γ ≤ |D.g z r a|}.indicator (fun _ => (1:ℝ)) := by
        funext a; by_cases h : D.γ ≤ |D.g z r a| <;> simp [hit,h,indicator,Set.indicator]
      rw [eq]; exact (integrable_const 1).indicator (measurableSet_le measurable_const (continuous_abs.measurable.comp (D.g_measurable z r)))
    have rhs := (integrable_const (μ:=D.amplitude) (indicator (cut (D.width z) t r))).add
      ((D.loss_int z r).const_mul (2/D.γ))
    have h := integral_mono signal_int rhs (fun a => amplitude_indicator (x:=D.width z r) (g:=D.g z r a) pos ht)
    simpa only [Pi.add_apply,integral_add (integrable_const _) ((D.loss_int z r).const_mul _),
      integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,integral_const_mul] using h
  · simp only [originalSignal,bounded,ite_false]; linarith [mul_nonneg (by positivity : 0 ≤ 2/D.γ) lossNonneg]

theorem enough_signal (D : Data M T ν Ω) (hν : 0 < ν) :
    4*M.lower*M.p*((T+1)*ν) ≤ ∫ z, originalSignal D z - (2/D.γ)*excess D z ∂D.law := by
  have pos := D.gamma_pos
  rw [integral_sub D.signal_int (D.width_loss_int.const_mul _),integral_const_mul]
  have loss := mul_le_mul_of_nonneg_left D.width_loss (by positivity : 0 ≤ 2/D.γ)
  have z : (2/D.γ)*(40*D.Δ*ν) = (80*D.Δ/D.γ)*ν := by ring
  rw [z] at loss
  have d := mul_le_mul_of_nonneg_right D.delta_signal hν.le
  have ppos := pow_pos M.honest_pos (M.context+1)
  have lo := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.lower (show 0 ≤ M.p from ppos.le)) hν.le
  linarith only [D.signal,loss,d,lo]

theorem total_nonneg (D : Data M T ν Ω) (z : Ω) : 0 ≤ totalError D z := by
  have pos := D.gamma_pos
  exact mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun s _ => D.vertical_nonneg s z)
    (Finset.sum_nonneg fun j _ => downward_nonneg _ _))

theorem total_integrable (D : Data M T ν Ω) : Integrable (totalError D) D.law :=
  ((integrable_finsetSum _ (fun s _ => D.vertical_int s)).add
    (integrable_finsetSum _ (fun j _ => D.order_int j))).const_mul _

theorem total_funded (D : Data M T ν Ω) (hν : 0 < ν) :
    (M.upper*M.p/M.error+1)*(∫ z, totalError D z ∂D.law) ≤ 2*M.lower*M.p*((T+1)*ν) := by
  have pos := D.gamma_pos
  have funding := mul_le_mul_of_nonneg_right D.delta_error hν.le
  rw [show 2*M.lower*M.p*((T+1)*ν) = (2*M.lower*M.p*(T+1))*ν by ring]
  apply le_trans _ funding
  have coeff : 0 ≤ M.upper*M.p/M.error+1 := by
    unfold Tests.p; have := M.upper_nonneg; have := M.honest_pos; have := M.error_pos; positivity
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ coeff
  simp only [totalError,integral_const_mul]
  rw [integral_add (integrable_finsetSum _ (fun s _ => D.vertical_int s))
    (integrable_finsetSum _ (fun j _ => D.order_int j)),integral_finsetSum _ (fun s _ => D.vertical_int s),
    integral_finsetSum _ (fun j _ => D.order_int j)]
  have vert := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => D.vertical_mean s)
  have ord := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => D.order_mean j)
  have all := mul_le_mul_of_nonneg_left (add_le_add vert ord) (by positivity : 0 ≤ 4/D.γ)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  exact all.trans_eq (by ring)

theorem vertical_upper (D : Data M T ν Ω) (z : Ω) (t : ℝ) (ht : D.γ/4 < t) (s : Vertical M) :
    mean (vertical M s) (fun r => indicator (cut (D.width z) t r)) ≤
      M.upper*Lax641446.WidthThreshold.target M s*D.v z+totalError D z := by
  have pos := D.gamma_pos
  have bound := mean_mono (vertical M s) (fun r => level_indicator (x:=D.width z r) pos ht)
  rw [mean_scale] at bound
  have scaled := mul_le_mul_of_nonneg_left (D.vertical_bound s z) (by positivity : 0 ≤ 4/D.γ)
  have upper := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.upper (target_nonneg M s)) (D.v_nonneg z)
  have ev := Finset.single_le_sum (s:=Finset.univ) (fun s _ => D.vertical_nonneg s z) (Finset.mem_univ s)
  have eo := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Ordered M) _ => downward_nonneg (ordered M j) (D.width z))
  have err := mul_le_mul_of_nonneg_left (ev.trans (le_add_of_nonneg_right eo)) (by positivity : 0 ≤ 4/D.γ)
  have fac : (4/D.γ)*(4*Lax641446.WidthThreshold.target M s*D.v z+D.vertical_error s z) =
      (16/D.γ)*Lax641446.WidthThreshold.target M s*D.v z+(4/D.γ)*D.vertical_error s z := by ring
  rw [fac] at scaled
  exact bound.trans (scaled.trans (add_le_add upper err))

/--
---
conclusion: Lax641446.WidthThreshold.threshold
---
Integrate all downward crossings over a common interval of thresholds. For each
exterior a minimum-cost threshold has total order error at most the coarea average.
Every threshold in the interval preserves the good-stage signal up to the amplitude
loss and satisfies the vertical bounds. The integrated signal lower bound uses only
the original amplitude kernel and its excess above the width.
-/
theorem threshold (M : Tests b) (T ν : ℝ) (hν : 0 < ν)
    {Ω : Type} [MeasurableSpace Ω] (D : Data M T ν Ω) : Nonempty (Exterior M T ν Ω) := by
  have pos := D.gamma_pos
  choose t interval costs using fun z => sweep (ordered M) (D.width z) (D.γ/4) (D.γ/2) (by linarith)
  let W := fun z => cut (D.width z) (t z)
  refine ⟨{
    law := D.law, probability := D.probability, v := D.v, error := totalError D, W := W
    v_nonneg := D.v_nonneg, error_nonneg := total_nonneg D, v_integrable := D.v_int
    error_integrable := total_integrable D
    lowerSignal := fun z => originalSignal D z-(2/D.γ)*excess D z
    signal_le := fun z => preserve_signal D z (t z) (interval z).2
    signal_integrable := D.signal_int.sub (D.width_loss_int.const_mul _)
    v_mean := D.v_mean, signal := enough_signal D hν, error_mean := total_funded D hν
    iid_upper := ?_, pattern_upper := ?_, order_upper := ?_
  }⟩
  · intro z; rw [← vertical_iid]; exact vertical_upper D z (t z) (interval z).1 none
  · intro z s; rw [← vertical_pattern]; exact vertical_upper D z (t z) (interval z).1 (some s)
  · intro z j s
    let e : Ordered M := (j,s)
    have each : violations (ordered M e) (W z) ≤ ∑ i, violations (ordered M i) (W z) :=
      Finset.single_le_sum (fun i _ => violation_nonneg (ordered M i) (W z)) (Finset.mem_univ e)
    have full := each.trans (costs z)
    have width : (D.γ/2-D.γ/4)=D.γ/4 := by ring
    rw [width,div_div_eq_mul_div] at full
    have vertical := Finset.sum_nonneg (s:=Finset.univ) (fun s _ => D.vertical_nonneg s z)
    let sum := ∑ i : Ordered M, downward (ordered M i) (D.width z)
    have scale := mul_le_mul_of_nonneg_left (show sum ≤ (∑ s, D.vertical_error s z)+sum from le_add_of_nonneg_left vertical) (by positivity : 0 ≤ 4/D.γ)
    rw [← order_cost M e]
    apply full.trans
    exact le_trans (le_of_eq (by dsimp [sum]; ring)) scale

end
end Lax641446Proofs.WidthThreshold
