import Lax641446.ScorePathSlope
import Mathlib.Tactic

namespace Lax641446Proofs.ScorePathSlope
open MeasureTheory Set Lax641446.ScorePathSlope
open scoped Interval BigOperators
noncomputable section
variable {I : Type} [Fintype I]

/--
---
conclusion: Lax641446.ScorePathSlope.decrease
---
Use the orientation to bound the negative derivative in each cell by
twice its defect. Integrate over the path and compare the coarse value
at both endpoints with the fine value there.
-/
theorem decrease (f : ℝ → ℝ) (a b : ℝ) (σ w : I → ℝ) (K : ℝ → I → ℝ)
    (sign : ∀ z, |σ z|≤1) (speed : ∀ z, 0≤w z ∧ w z≤2)
    (path : ∀ u∈Icc (0:ℝ) 1, HasDerivAt f (derivative σ w K u) u)
    (di : IntervalIntegrable (derivative σ w K) volume 0 1) (ld : IntervalIntegrable (defect σ K) volume 0 1) :
    max (a-b) 0 ≤ |a-f 0|+|b-f 1|+2*(∫ u in (0:ℝ)..1, defect σ K u) := by
  have control (u : ℝ) (z : I) : |σ z*K u z|≤|K u z| := by
    rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (sign z) (abs_nonneg (K u z))
  have nonnegative (u : ℝ) : 0≤defect σ K u := Finset.sum_nonneg fun z _ =>
    sub_nonneg.mpr ((le_abs_self _).trans (control u z))
  have localBound (u : ℝ) : -derivative σ w K u≤2*defect σ K u := by
    unfold derivative defect
    rw [←Finset.sum_neg_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    rcases le_total 0 (σ z*K u z) with hp|hn
    · exact (neg_nonpos.mpr (mul_nonneg (speed z).1 hp)).trans
        (mul_nonneg (by norm_num) (sub_nonneg.mpr ((le_abs_self _).trans (control u z))))
    · have h := mul_le_mul_of_nonpos_right (speed z).2 hn
      linarith [abs_nonneg (K u z)]
  have integral := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) di.neg (ld.const_mul 2)
    (fun u _ => localBound u)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=f) (f':=derivative σ w K) (fun u h => path u (by simpa using h)) di
  change (∫ u in (0:ℝ)..1, -derivative σ w K u)≤∫ u in (0:ℝ)..1, 2*defect σ K u at integral
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,eq] at integral
  have net := intervalIntegral.integral_nonneg (μ:=volume) (by norm_num : (0:ℝ)≤1) (fun u _ => nonnegative u)
  apply max_le
  · linarith [le_abs_self (a-f 0),neg_abs_le (b-f 1)]
  · linarith [abs_nonneg (a-f 0),abs_nonneg (b-f 1)]

/--
---
conclusion: Lax641446.ScorePathSlope.expected
---
Average the path inequality over the forced experiment. Each endpoint
costs one stage error and fine backward variation costs eight.
-/
theorem expected {Z : Type} [MeasurableSpace Z] (P : Measure Z)
    (a b : Z → ℝ) (f : Z → ℝ → ℝ) (σ w : Z → I → ℝ) (K : Z → ℝ → I → ℝ) (Δ ν : ℝ)
    (sign : ∀ x z, |σ x z|≤1) (speed : ∀ x z, 0≤w x z ∧ w x z≤2)
    (path : ∀ x u, u∈Icc (0:ℝ) 1 → HasDerivAt (f x) (derivative (σ x) (w x) (K x) u) u)
    (di : ∀ x, IntervalIntegrable (derivative (σ x) (w x) (K x)) volume 0 1)
    (ld : ∀ x, IntervalIntegrable (defect (σ x) (K x)) volume 0 1)
    (ab : Integrable (fun x => max (a x-b x) 0) P)
    (li : Integrable (fun x => |a x-f x 0|) P) (ri : Integrable (fun x => |b x-f x 1|) P)
    (cost : Integrable (fun x => ∫ u in (0:ℝ)..1, defect (σ x) (K x) u) P)
    (left : (∫ x, |a x-f x 0| ∂P)≤Δ*ν) (right : (∫ x, |b x-f x 1| ∂P)≤Δ*ν)
    (fine : (∫ x, (∫ u in (0:ℝ)..1, defect (σ x) (K x) u) ∂P)≤4*Δ*ν) :
    (∫ x, max (a x-b x) 0 ∂P)≤10*Δ*ν := by
  let ℓ (x : Z) := |a x-f x 0|
  let h (x : Z) := |b x-f x 1|
  let d (x : Z) := ∫ u in (0:ℝ)..1, defect (σ x) (K x) u
  have isum : Integrable (fun x => ℓ x+h x) P := li.add ri
  have id : Integrable (fun x => 2*d x) P := cost.const_mul 2
  calc
    _ ≤ ∫ x, (ℓ x+h x)+2*d x ∂P := integral_mono ab (isum.add id) (fun x =>
      Lax641446.ScorePathSlope.decrease (f x) _ _ _ _ _ (sign x) (speed x) (path x) (di x) (ld x))
    _ = ((∫ x, ℓ x ∂P)+(∫ x, h x ∂P))+2*(∫ x, d x ∂P) := by
      rw [integral_add isum id,integral_add (show Integrable ℓ P from li) (show Integrable h P from ri),
        integral_const_mul]
    _ ≤ 10*Δ*ν := by
      change (∫ x, ℓ x ∂P)≤_ at left
      change (∫ x, h x ∂P)≤_ at right
      change (∫ x, d x ∂P)≤_ at fine
      linarith

end
end Lax641446Proofs.ScorePathSlope
