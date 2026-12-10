import Lax641446.ScoreMarking
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreMarking
open MeasureTheory ProbabilityTheory Set Filter Lax641446.ScoreMarking
open Lax641446.FiniteWeights
noncomputable section

variable {n : ℕ} {Ω : Fin n → Type} [∀ i, MeasurableSpace (Ω i)]
variable (μ : (i : Fin n) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
variable (hit : (i : Fin n) → Ω i → Bool) (mh : ∀ i, Measurable (hit i))

include mh

private theorem bitLp (i : Fin n) : MemLp (fun x => indicator (hit i x)) 2 (μ i) := by
  apply MemLp.of_bound ((measurable_of_finite Lax641446.FiniteWeights.indicator).comp (mh i)).aestronglyMeasurable 1
  filter_upwards with x
  cases hh : hit i x <;> norm_num [Lax641446.FiniteWeights.indicator,hh]

private theorem sumLp : MemLp (count hit) 2 (Measure.pi μ) := by
  unfold count
  exact memLp_finsetSum Finset.univ (fun i _ => (bitLp μ hit mh i).comp_measurePreserving (measurePreserving_eval μ i))

private theorem average_count : (∫ x, count hit x ∂Measure.pi μ) =
    ∑ i, ∫ x, indicator (hit i x) ∂μ i := by
  unfold count
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have h := measurePreserving_eval μ i
    have mf := (measurable_of_finite Lax641446.FiniteWeights.indicator).comp (mh i)
    simpa only [h.map_eq, Function.comp_apply, Function.eval] using
      (integral_map (μ := Measure.pi μ) h.measurable.aemeasurable mf.aestronglyMeasurable).symm
  · intro i _
    exact ((bitLp μ hit mh i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two

/--
---
conclusion: Lax641446.ScoreMarking.tail
---
Independent indicator variances add. Each variance is its mean minus
the square of its mean. Exceeding twice the allowed mean count thus
requires a deviation of at least the allowed mean count.
-/
theorem tail (hn : 0 < n) (b : ℝ) (pos : 0 < b)
    (means : ∀ i, (∫ x, indicator (hit i x) ∂μ i) ≤ b) :
    (Measure.pi μ).real {x | 2*n*b < count hit x} ≤ 1/(n*b) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have cpos : 0 < (n:ℝ)*b := mul_pos np pos
  have avg : (∫ x, count hit x ∂Measure.pi μ) ≤ n*b := by
    rw [average_count μ hit mh]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => means i)
  have var : variance (count hit) (Measure.pi μ) ≤ n*b := by
    have hv := variance_sum_pi (bitLp μ hit mh)
    have eq : count hit = ∑ i, fun x => indicator (hit i (x i)) := by
      funext x
      simp [count,Finset.sum_apply]
    rw [eq,hv]
    calc
      _ ≤ ∑ _ : Fin n, b := by
        apply Finset.sum_le_sum
        intro i _
        rw [variance_eq_sub (bitLp μ hit mh i)]
        have sq : (fun x => indicator (hit i x))^2 = (fun x => indicator (hit i x)) := by
          funext x
          cases hh : hit i x <;> simp [Pi.pow_apply,hh,Lax641446.FiniteWeights.indicator]
        rw [sq]
        exact (sub_le_self _ (sq_nonneg _)).trans (means i)
      _ = _ := by simp
  have ev : {x | 2*n*b < count hit x} ⊆
      {x | (n:ℝ)*b ≤ |count hit x-(∫ y, count hit y ∂Measure.pi μ)|} := by
    intro x hx
    change (n:ℝ)*b ≤ |count hit x-(∫ y, count hit y ∂Measure.pi μ)|
    refine le_trans ?_ (le_abs_self _)
    change 2*n*b < count hit x at hx
    linarith only [avg,hx]
  have cheb := meas_ge_le_variance_div_sq (sumLp μ hit mh) cpos
  have bd : variance (count hit) (Measure.pi μ)/((n:ℝ)*b)^2 ≤ 1/(n*b) := by
    calc
      _ ≤ ((n:ℝ)*b)/((n:ℝ)*b)^2 := div_le_div_of_nonneg_right var (sq_nonneg _)
      _ = _ := by field_simp
  have sm := (measure_mono ev).trans (cheb.trans (ENNReal.ofReal_le_ofReal bd))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top sm
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

/--
---
conclusion: Lax641446.ScoreMarking.zero
---
A nonnegative count with zero integral vanishes almost surely.
-/
theorem zero (means : ∀ i, (∫ x, indicator (hit i x) ∂μ i) = 0) :
    (Measure.pi μ) {x | 0 < count hit x} = 0 := by
  have h0 : (∫ x, count hit x ∂Measure.pi μ) = 0 := by simp [average_count μ hit mh,means]
  have nonneg (x) : 0 ≤ count hit x :=
    Finset.sum_nonneg fun i _ => by cases hit i (x i) <;> norm_num [Lax641446.FiniteWeights.indicator]
  have ae := (integral_eq_zero_iff_of_nonneg nonneg (sumLp μ hit mh |>.integrable one_le_two)).mp h0
  apply measure_mono_null (t := {x | count hit x ≠ 0}) (fun x hx => ne_of_gt hx)
  exact ae_iff.mp ae

omit mh in
/--
---
conclusion: Lax641446.ScoreMarking.marked
---
Sum the two families of descriptor events and the one shared-slot
event. Different descriptors can depend on the same trials.
-/
theorem marked {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K m n : ℕ) (β p least : ℝ) (plain hits : Fin K → Set Ω) (shared : Set Ω)
    (hp : 0 < β) (hl : 0 < least) (l1 : least ≤ 1)
    (plain_bound : ∀ i, μ.real (plain i) ≤ 1/(m*β))
    (hit_bound : ∀ i, μ.real (hits i) ≤ 1/(m*β*least))
    (shared_bound : μ.real shared ≤ 2/(n*p)) :
    μ.real ((⋃ i, plain i) ∪ (⋃ i, hits i) ∪ shared) ≤ 2*K/(m*β*least)+2/(n*p) := by
  have denom : 1/((m:ℝ)*β) ≤ 1/(m*β*least) := by
    by_cases hm : m = 0
    · simp [hm]
    · have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      exact one_div_le_one_div_of_le (mul_pos (mul_pos mp hp) hl)
        (mul_le_of_le_one_right (by positivity) l1)
  have events (E : Fin K → Set Ω) (bnd : ∀ i, μ.real (E i) ≤ 1/(m*β*least)) :
      μ.real (⋃ i, E i) ≤ K*(1/(m*β*least)) := by
    apply (measureReal_iUnion_fintype_le E).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bnd i)
  have a := events plain fun i => (plain_bound i).trans denom
  have b := events hits hit_bound
  have u := measureReal_union_le (μ := μ) (⋃ i, plain i) (⋃ i, hits i)
  have v := measureReal_union_le (μ := μ) ((⋃ i, plain i) ∪ ⋃ i, hits i) shared
  calc
    _ ≤ K*(1/(m*β*least))+K*(1/(m*β*least))+2/(n*p) := v.trans (add_le_add (u.trans (add_le_add a b)) shared_bound)
    _ = _ := by ring

end
end Lax641446Proofs.ScoreMarking
