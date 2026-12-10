import Lax641446.GoodScoreStage
import Lax641446Proofs.ScoreAmplitudeBounds

namespace Lax641446Proofs.GoodScoreStage
open MeasureTheory Set Filter Lax641446.GoodScoreStage
open Lax641446Proofs.ScoreErasureProduct
open scoped Classical
noncomputable section

private theorem estimates (Z : Observation) (γ B : ℝ) (hg : 0 ≤ γ)
    (cap : ∀ x, |Z.clipped x| ≤ 8*B) (cutoff : ∀ x, B < Z.exterior x → Z.clipped x = 0) :
    Z.second ≤ 8*B*Z.first ∧
    Z.second ≤ 64*B^2*Z.chance γ B + 2*γ*Z.first + Z.distance := by
  let A := {x | γ ≤ |Z.coarse x| ∧ Z.exterior x ≤ B}
  let b := Z.clipped
  let g := Z.coarse
  have ma : MeasurableSet A := (measurableSet_le measurable_const (continuous_abs.measurable.comp Z.coarse_m)).inter
    (measurableSet_le Z.exterior_m measurable_const)
  have rb : Regular b := ⟨Z.clipped_m,8*B,cap⟩
  have ra : Integrable (fun x => |b x|) Z.law := (rb.integrable _).abs
  have r2 := rb.sq.integrable Z.law
  have one : Integrable (A.indicator (fun _ => (1:ℝ))) Z.law := (integrable_const _).indicator ma
  have chance : (∫ x, A.indicator (fun _ => (1:ℝ)) x ∂Z.law) = Z.chance γ B := by
    rw [integral_indicator ma,integral_const]
    simp [Observation.chance,A]
  constructor
  · have point (x) : (b x)^2 ≤ 8*B*|b x| := by
      nlinarith only [mul_le_mul_of_nonneg_right (cap x) (abs_nonneg (b x)),sq_abs (b x)]
    have le := integral_mono r2 (ra.const_mul (8*B)) point
    simpa only [integral_const_mul,Observation.first,Observation.second,b] using le
  · have point (x) : (b x)^2 ≤ 64*B^2*A.indicator (fun _ => (1:ℝ)) x + 2*γ*|b x| + (b x-g x)^2 := by
      by_cases hit : x ∈ A
      · rw [Set.indicator_of_mem hit]
        nlinarith only [pow_le_pow_left₀ (abs_nonneg (b x)) (cap x) 2,sq_abs (b x),
          mul_nonneg hg (abs_nonneg (b x)),sq_nonneg (b x-g x)]
      · rw [Set.indicator_of_notMem hit,mul_zero,zero_add]
        by_cases ok : Z.exterior x ≤ B
        · have small : |g x| < γ := lt_of_not_ge (fun q => hit ⟨q,ok⟩)
          have prod : b x*g x ≤ |b x| * γ := (le_abs_self _).trans
            ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left small.le (abs_nonneg _)))
          nlinarith only [prod,sq_nonneg (g x)]
        · have bz : b x = 0 := cutoff x (lt_of_not_ge ok)
          simpa [bz] using sq_nonneg (g x)
    have hi := one.const_mul (64*B^2)
    have lo := ra.const_mul (2*γ)
    have ge := integral_mono r2 ((hi.add lo).add Z.difference_int) point
    simp only [Pi.add_apply] at ge
    rw [integral_add (show Integrable (fun x => 64*B^2*A.indicator (fun _ => (1:ℝ)) x + 2*γ*|b x|) Z.law
       from hi.add lo) Z.difference_int,integral_add hi lo,integral_const_mul,integral_const_mul,chance] at ge
    simpa only [b,Observation.second,Observation.first,Observation.distance] using ge

/--
---
conclusion: Lax641446.GoodScoreStage.select
---
Sum the stage defects to count the bad stages. Each such stage costs
at most the clipping bound times its first moment. At a good stage
the part below the coarse threshold costs at most twice the threshold
times the first moment plus the squared approximation error.
-/
theorem select {M : ℕ} (number : 0 < M) (Z : Fin M → Observation) (defect : Fin M → ℝ)
    (ν p T c Δ γ B K : ℝ) (variance_pos : 0 < ν) (p_pos : 0 < p) (c_pos : 0 < c)
    (delta_pos : 0 < Δ) (gamma_pos : 0 ≤ γ) (bound_pos : 0 < B) (moment_nonneg : 0 ≤ K)
    (enough : 32*B*K*(T+3) ≤ M*c*Δ) (threshold : 16*γ*K ≤ c)
    (defect_nonneg : ∀ j, 0 ≤ defect j) (defect_sum : ∑ j, defect j ≤ (T+3)*ν)
    (cap : ∀ j x, |(Z j).clipped x| ≤ 8*B)
    (cutoff : ∀ j x, B < (Z j).exterior x → (Z j).clipped x = 0)
    (first : ∀ j, (Z j).first ≤ K*p*ν)
    (signal : M*c*p*ν ≤ ∑ j, (Z j).second)
    (distance : (∑ j, (Z j).distance) ≤ M*c*p*ν/10) :
    ∃ j, defect j ≤ Δ*ν ∧ (c/(128*B^2))*p*ν ≤ (Z j).chance γ B := by
  let bad := Finset.univ.filter (fun j => Δ*ν < defect j)
  have count : (bad.card:ℝ)*Δ ≤ T+3 := by
    have lo := Finset.sum_le_sum (s := bad) (f := fun _ => Δ*ν) (g := defect) fun i hi => (Finset.mem_filter.mp hi).2.le
    have inc := Finset.sum_le_sum_of_subset_of_nonneg (s := bad) (t := Finset.univ)
      (Finset.subset_univ _) (fun i _ _ => defect_nonneg i)
    have total := (lo.trans inc).trans defect_sum
    simp only [Finset.sum_const,nsmul_eq_mul] at total
    exact le_of_mul_le_mul_right (by linarith only [total] : ((bad.card:ℝ)*Δ)*ν ≤ (T+3)*ν) variance_pos
  have bad_cost : (bad.card:ℝ)*(8*B*(K*p*ν)) ≤ M*c*p*ν/4 := by
    have graded := (mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 32*B*K)).trans enough
    have divided : 32*B*K*(bad.card:ℝ) ≤ M*c := le_of_mul_le_mul_right (by linarith only [graded]) delta_pos
    nlinarith only [mul_le_mul_of_nonneg_right divided (mul_pos p_pos variance_pos).le]
  by_contra! miss
  have per (j) : (Z j).second ≤ (if j ∈ bad then 8*B*(K*p*ν) else 0) +
      (c*p*ν/2 + 2*γ*(K*p*ν)) + (Z j).distance := by
    obtain ⟨first_bound,second_bound⟩ := estimates (Z j) γ B gamma_pos (cap j) (cutoff j)
    by_cases bj : j ∈ bad
    · rw [if_pos bj]
      have dom := first_bound.trans (mul_le_mul_of_nonneg_left (first j) (by positivity))
      have d0 : 0 ≤ (Z j).distance := integral_nonneg fun _ => sq_nonneg _
      linarith only [dom,d0,show 0 ≤ c*p*ν/2+2*γ*(K*p*ν) by positivity]
    · rw [if_neg bj,zero_add]
      have good : defect j ≤ Δ*ν := le_of_not_gt (fun no => bj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩))
      have chance := (miss j good).le
      have paid : 64*B^2*(Z j).chance γ B ≤ c*p*ν/2 := by
        calc
          _ ≤ 64*B^2*(c/(128*B^2)*p*ν) := mul_le_mul_of_nonneg_left chance (by positivity)
          _ = _ := by field_simp; ring
      linarith only [second_bound,paid,mul_le_mul_of_nonneg_left (first j) (by positivity : 0 ≤ 2*γ)]
  have high := (signal.trans (Finset.sum_le_sum fun j _ => per j))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at high
  have count_sum : (∑ j : Fin M, if j ∈ bad then 8*B*(K*p*ν) else 0) =
      (bad.card:ℝ)*(8*B*(K*p*ν)) := by rw [Fintype.sum_ite_mem]; simp
  rw [count_sum] at high
  have mpos : (0:ℝ) < M := by exact_mod_cast number
  have low := mul_le_mul_of_nonneg_right threshold (by positivity : 0 ≤ (M:ℝ)*p*ν)
  nlinarith only [high,bad_cost,distance,low,show 0 < (M:ℝ)*c*p*ν by positivity]

end
end Lax641446Proofs.GoodScoreStage
