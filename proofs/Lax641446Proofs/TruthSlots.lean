import Lax641446.TruthSlots
import Lax641446Proofs.ConditionalComparisons
import Mathlib.Tactic

namespace Lax641446Proofs.TruthSlots
open Lax641446.ExteriorSelection Lax641446.PrimitiveFamily Lax641446.RoundedScores
open Lax641446.DemandSlots Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.FiniteWeights
open Lax641446.TruthSlots Lax641446Proofs.PrefixLaws Lax641446Proofs.ConditionalComparisons
open MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem and_value {b n : ℕ} (w : Assignment b) (r : Fin n → Predicate b) :
    indicator (conjunction r w) = ∏ i, indicator (r i w) := by
  by_cases all : ∀ i, r i w = true
  · simp [conjunction,all,indicator]
  · obtain ⟨i,miss⟩ := not_forall.mp all
    have zero : indicator (r i w)=0 := by simp [indicator,miss]
    rw [Finset.prod_eq_zero (f:=fun j => indicator (r j w)) (Finset.mem_univ i) zero]
    simp [conjunction,all,indicator]

theorem truth_rate {b : ℕ} (D : BitSystem b) (n : ℕ) (w : Assignment b) (good : Perfect D w) :
    mean (repeated D n) (fun r => indicator (r w)) = (system D).honest^n := by
  obtain ⟨R⟩ := Lax641446.PrimitiveFamily.build D
  have calibrated (i) : mean ((system D).law i) (fun r => indicator (r w)) = (system D).target i :=
    R.evaluates w good i
  have primary : mean (mixture (system D)) (fun r => indicator (r w))=(system D).honest := by
    rw [mean_mixture]; simp only [calibrated]; rfl
  rw [repeated,productLaw,mean_map]
  change (∑ r : Fin n → Predicate b, (∏ i, (mixture (system D)).weight (r i))*indicator (conjunction r w))=_
  simp_rw [and_value,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (r : Predicate b) => (mixture (system D)).weight r*indicator (r w))]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact congrArg (fun x : ℝ => x^n) primary

theorem evaluate_slot {b : ℕ} (L : Law (Predicate b)) (s : ℝ) (w : Assignment b) (G : ℝ → ℝ) (B : Score b) :
    slot L s (fun y => G (y w)) B = step (mean L (fun r => indicator (r w))) s G (B w) := by
  let U := ∫ u in (-1:ℝ)..1, G (B w+s*u)
  have each (r : Predicate b) :
      (∫ u in (-1:ℝ)..1, G (B w+s*u*indicator (r w))) =
        (U-2*G (B w))*indicator (r w)+2*G (B w) := by
    cases r w <;> simp only [indicator,Bool.false_eq_true,ite_false,ite_true,mul_zero,mul_one,zero_add,add_zero]
    · rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    · dsimp [U]; ring
  simp only [slot,step,each,mean_add,mean_const,mean_scale]
  dsimp [U]; ring

theorem evaluate_stack {b : ℕ} (L : Law (Predicate b)) (ss : List ℝ) (w : Assignment b) (G : ℝ → ℝ) (B : Score b) :
    stack L ss (fun y => G (y w)) B = average (mean L (fun r => indicator (r w))) ss G (B w) := by
  induction ss generalizing B with
  | nil => rfl
  | cons s ss ih =>
    change slot L s (stack L ss (fun y => G (y w))) B = _
    rw [funext ih]; exact evaluate_slot L s w _ B

/--
---
conclusion: Lax641446.TruthSlots.witness
---
The masked values of a quadratic line oracle satisfy parity. Consequently its
evaluation calibrates every type, and independent conjunctions multiply the
honest truth probability. Splitting each amplitude integral according to
whether the sampled predicate holds gives the scalar law for the truth score.
-/
theorem witness (X : Source) (yes : Positive X) : AtWitness X := by
  obtain ⟨D,f,t,stages,lines,ordinary,scales_ok,law,cost⟩ := yes
  let w := D.questions.encode D.walk.bit f
  have ok : Perfect D w := by
    refine ⟨D.questions.parity D.walk.bit f lines,?_⟩
    intro j e pos
    apply Lax641446.FieldQuestions.encode_accepts _ _ D.walk.nontrivial_bit _ f e
    revert e
    exact Fin.cases (Lax641446.FieldQuestions.line_accepts _ f lines) ordinary j
  refine ⟨w,(system D).honest^t,stages,scales_ok,?_,cost⟩
  intro g mg bounds
  rw [law w g mg bounds,evaluate_stack,truth_rate D t w ok]
  rfl

end
end Lax641446Proofs.TruthSlots
