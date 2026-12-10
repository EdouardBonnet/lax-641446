import Lax641446.ScoreMoments
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreMoments

open MeasureTheory Lax641446.RoundedScores Lax641446.NumericalExperiments

noncomputable section
open scoped Classical

private def pos (x : ℝ) : ℝ := if 1/4 ≤ x then 1 else 0
private def neg (x : ℝ) : ℝ := if x ≤ -(1:ℝ)/4 then 1 else 0

private theorem point (x : ℝ) : x^2 ≤ 1/16 + (5/384)*x^4 + (96/5)*(pos x+neg x) := by
  have high : x^2 ≤ (5/384)*x^4 + 96/5 := by nlinarith only [sq_nonneg (5*x^2-192)]
  unfold pos neg
  split_ifs with h₁ h₂ h₃ <;> try linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1/4-x) (by linarith : 0 ≤ 1/4+x),sq_nonneg (x^2)]

private theorem bit_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {u | p u}) :
    Integrable (fun x => if p x then (1:ℝ) else 0) μ := by
  have eq : (fun x => if p x then (1:ℝ) else 0) = ({u | p u} : Set Ω).indicator (fun _ => 1) := by
    funext x; by_cases h : p x <;> simp [Set.indicator,h]
  rw [eq]; exact (integrable_const (μ := μ) _).indicator hp

theorem template_tails {k : ℕ} (D : Template k) (z : Fin D.seeds → (Fin D.dimension → ℝ) → ℝ)
    (mz : ∀ s, Measurable (z s)) (R : ℝ) (bound : ∀ s, ∀ᵐ x ∂D.law (D.pattern s), |z s x|≤R)
    (mass : Lax641446.FiniteWeights.total D.experiment.law=1)
    (second : (1:ℝ)/6≤D.average (fun s x => (z s x)^2)) (fourth : D.average (fun s x => (z s x)^4)≤4)
    (symmetry : ∀ E : Set ℝ, MeasurableSet E → D.average (fun s x => E.indicator (fun _ => 1) (z s x)) =
      D.average (fun s x => E.indicator (fun _ => 1) (-z s x))) :
    (25:ℝ)/18432≤D.average (fun s x => if (1:ℝ)/4≤z s x then 1 else 0) ∧
    (25:ℝ)/18432≤D.average (fun s x => if z s x≤ -(1:ℝ)/4 then 1 else 0) := by
  have even := symmetry (Set.Ici ((1:ℝ)/4)) measurableSet_Ici
  have f (t : ℝ) : (Set.Ici ((1:ℝ)/4)).indicator (fun _ => (1:ℝ)) t = pos t := by
    simp [Set.indicator,pos]
  have g (t : ℝ) : (Set.Ici ((1:ℝ)/4)).indicator (fun _ => (1:ℝ)) (-t) = neg t := by
    rw [f]; unfold pos neg
    have eq : (1:ℝ)/4 ≤ -t ↔ t ≤ -(1:ℝ)/4 := by constructor <;> intro h <;> linarith
    simp only [eq]
  change D.average (fun s x => (Set.Ici ((1:ℝ)/4)).indicator (fun _ => 1) (z s x)) =
    D.average (fun s x => (Set.Ici ((1:ℝ)/4)).indicator (fun _ => 1) (-z s x)) at even
  simp only [g,f] at even
  have per (s : Fin D.seeds) :
      (∫ x, (z s x)^2 ∂(D.law (D.pattern s))) ≤
        (1/16)*(∫ _, (1:ℝ) ∂(D.law (D.pattern s))) +
        (5/384)*(∫ x, (z s x)^4 ∂(D.law (D.pattern s))) +
        (96/5)*((∫ x, pos (z s x) ∂(D.law (D.pattern s))) + ∫ x, neg (z s x) ∂(D.law (D.pattern s))) := by
    let μ := D.law (D.pattern s)
    let _ : IsFiniteMeasure μ := D.finite _
    have zm := mz s
    have powI (d : ℕ) : Integrable (fun x => (z s x)^d) μ := by
      apply (integrable_const (R^d)).mono' (zm.pow_const d).aestronglyMeasurable
      filter_upwards [bound s] with x hx
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx d
    have posI : Integrable (fun x => pos (z s x)) μ := bit_integrable (zm measurableSet_Ici)
    have negI : Integrable (fun x => neg (z s x)) μ := bit_integrable (zm measurableSet_Iic)
    have addI := ((integrable_const (μ:=μ) ((1:ℝ)/16)).add ((powI 4).const_mul (5/384))).add ((posI.add negI).const_mul (96/5))
    have ineq := integral_mono (powI 2) addI (fun x => point (z s x))
    have ev : (∫ x, ((1:ℝ)/16 + (5/384)*(z s x)^4 + (96/5)*(pos (z s x)+neg (z s x))) ∂μ) =
      (1/16)*(∫ _, (1:ℝ) ∂μ) +(5/384)*(∫ x, (z s x)^4 ∂μ) +(96/5)*((∫ x, pos (z s x) ∂μ)+(∫ x, neg (z s x) ∂μ)) := by
      rw [integral_add,integral_add,integral_const_mul,integral_const_mul,integral_add posI negI]
      · simp [integral_const,smul_eq_mul,mul_comm]
      · exact integrable_const _
      · exact (powI 4).const_mul _
      · exact (integrable_const _).add ((powI 4).const_mul _)
      · exact (posI.add negI).const_mul _
    exact ineq.trans_eq ev
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => mul_le_mul_of_nonneg_left (per s) (show 0 ≤ (D.seed s : ℝ) by exact_mod_cast D.nonnegative s))
  have average : D.average (fun s x => (z s x)^2) ≤ 1/16*D.average (fun _ _ => 1) +
      (5/384)*D.average (fun s x => (z s x)^4) +
      (96/5)*(D.average (fun s x => pos (z s x)) + D.average (fun s x => neg (z s x))) := by
    unfold Template.average
    simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib,mul_left_comm (5/384 : ℝ),mul_left_comm (96/5 : ℝ),mul_left_comm (1/16 : ℝ)] at sum ⊢
    exact sum
  change 1/6 ≤ D.average (fun s x => (z s x)^2) at second
  change D.average (fun s x => (z s x)^4) ≤ 4 at fourth
  have normalized : D.average (fun _ _ => 1) = 1 := by
    simpa only [Lax641446.FiniteWeights.total,mul_one] using
      (D.integrate (fun _ => 1)).trans (by simpa only [Lax641446.FiniteWeights.total,mul_one] using mass)
  rw [normalized] at average
  change _ ≤ D.average (fun s x => pos (z s x)) ∧ _ ≤ D.average (fun s x => neg (z s x))
  constructor <;> linarith


/--
---
conclusion: Lax641446.ScoreMoments.tails
---
Apply the scalar square inequality to the score, splitting at the two tail thresholds.
Taking expectations gives a lower bound on the sum of the 2 tail probabilities.
Symmetry makes their masses equal.
-/
theorem tails (X : Source) (w : Assignment X.bits)
    (second : (1:ℝ)/6 ≤ X.demand.average (fun s x => (X.demandScore s x w)^2))
    (fourth : X.demand.average (fun s x => (X.demandScore s x w)^4) ≤ 4)
    (symmetry : ∀ E : Set ℝ, MeasurableSet E →
      X.demand.average (fun s x => E.indicator (fun _ => 1) (X.demandScore s x w)) =
      X.demand.average (fun s x => E.indicator (fun _ => 1) (-X.demandScore s x w))) :
    (25:ℝ)/18432 ≤ X.demand.average (fun s x => if (1:ℝ)/4 ≤ X.demandScore s x w then 1 else 0) ∧
    (25:ℝ)/18432 ≤ X.demand.average (fun s x => if X.demandScore s x w ≤ -(1:ℝ)/4 then 1 else 0) := by
  exact template_tails X.demand (fun s x => X.demandScore s x w)
    (fun s => (measurable_pi_apply w).comp (X.demand_measurable s)) X.coding.radius
    (fun s => (X.demand_local s).mono (fun _ h => h.2 w)) X.norm second fourth symmetry

end
end Lax641446Proofs.ScoreMoments
