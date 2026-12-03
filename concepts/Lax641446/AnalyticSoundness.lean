import Lax641446.PrimitiveFamily
import Lax641446.RareConjunction
import Lax641446.WidthThreshold

/-!
---
title: Soundness of the comparison forms from the primitive and score estimates
type: theorem
---
A low-cost Boolean lookup of positive variance would produce an exterior whose
response meets the rare-event criterion. Its valuation would decode to one assignment
passing all ordinary bit tests in an unsatisfiable instance.
-/

namespace Lax641446.AnalyticSoundness

open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.FiniteWeights MeasureTheory

/-- The ordinary bit tests, the numerical repetition parameters, and the exterior estimates
for a Boolean lookup whose score cost is at most 100 times κ times its variance. -/
def Negative (X : Source) (κ : ℕ) : Prop :=
  ∃ (D : PrimitiveFamily.BitSystem X.bits) (η : ℝ) (M : Tests X.bits),
  M.system = PrimitiveFamily.system D ∧
  (0 ≤ M.tolerance ∧ M.tolerance ≤ 1/10^8) ∧
  (∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*M.tolerance < η) ∧
  (∀ y, ∃ j, η ≤ 1-(D.test j).accept y) ∧
  Nonempty (RareConjunction.Parameters M) ∧
  ∀ h : Score X.bits → Bool, Measurable h →
    let m := X.demand.average (fun s x => indicator (h (X.demandScore s x)))
    let ν := m*(1-m)
    0 < ν → X.comparison.average (fun s x => disagree (h (X.first s x)) (h (X.second s x))) ≤ 100*κ*ν →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (WidthThreshold.Data M (100*κ) ν Ω)

axiom rejects (X : Source) (κ : ℕ) (no : Negative X κ) : X.Rejects κ


end Lax641446.AnalyticSoundness
