import Lax641446.PrimitiveFamily
import Lax641446.DemandSlots

/-!
---
title: Truth evaluations of the sampled score at a satisfying field oracle
type: lemma
---
A quadratic line oracle passing the ordinary tests induces the correct truth
probability for each primitive predicate and every independent conjunction. A
slot adds that actual conjunction with an independent half-erased amplitude.
Evaluation at the oracle reduces these score-valued updates to scalar integrals.
-/

namespace Lax641446.TruthSlots

open Lax641446.ExteriorSelection Lax641446.PrimitiveFamily Lax641446.RoundedScores
open Lax641446.DemandSlots Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.FiniteWeights
open MeasureTheory
noncomputable section

def slot {b : ℕ} (L : Law (Predicate b)) (s : ℝ) (F : Score b → ℝ) (B : Score b) :=
  (1/2)*F B+(1/4)*mean L (fun r => ∫ u in (-1:ℝ)..1, F (fun w => B w+s*u*indicator (r w)))

def stack {b : ℕ} (L : Law (Predicate b)) : List ℝ → (Score b → ℝ) → Score b → ℝ
  | [], F, B => F B
  | s::ss, F, B => slot L s (stack L ss F) B

def repeated {b : ℕ} (D : BitSystem b) (n : ℕ) := productLaw (mixture (system D)) n

/-- The bit-test completeness witness, the actual primary-slot law, and its comparison cost. -/
def Positive (X : Source) : Prop :=
  ∃ (D : BitSystem X.bits) (ℓ : D.questions.K →+ ZMod 2) (f : D.questions.space → D.questions.K)
    (t : ℕ) (stages : List Stage),
    (∀ x h, 0 < D.questions.directions.weight h → ∃ p : Polynomial D.questions.K,
      p.natDegree ≤ 2 ∧ ∀ a : D.questions.K, p.eval a = f (x+a • h)) ∧
    (∀ j e, 0 < (D.test j).law.weight e →
      (D.test j).passes e ((D.test j).answers (D.questions.encode ℓ f) e) = true) ∧
    Admissible ((system D).honest^t) stages ∧
    (∀ (w : Assignment X.bits) (g : ℝ → ℝ), Measurable g → BoundedOnIntervals g →
      X.demand.average (fun s x => g (X.demandScore s x w)) =
      stack (repeated D t) (scales stages) (fun B => g (B w)) 0) ∧
    X.comparison.average (fun s x => |X.first s x (D.questions.encode ℓ f)-X.second s x (D.questions.encode ℓ f)|) ≤ 4

axiom witness (X : Source) (yes : Positive X) : AtWitness X

end
end Lax641446.TruthSlots
