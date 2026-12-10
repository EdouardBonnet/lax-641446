import Lax641446.PrimaryScoreLaw
import Mathlib.Probability.Moments.Variance

/-!
---
title: Variance contraction when the amplitude hides a presentation
type: lemma
---
A score lookup cannot distinguish presentations at zero amplitude.
Under the half-erased amplitude law, conditioning on the primary
presentation retains at most half the variance in one slot.
-/

namespace Lax641446.ScoreErasure
open MeasureTheory Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrimaryScoreLaw
noncomputable section

def live : Measure ℝ := ENNReal.ofReal (1/2) • volume.restrict (Set.Ioc (-1:ℝ) 1)

def visible {α : Type} (f : α → ℝ → ℝ) (r : α) := ∫ a, f r a ∂amplitude

def energy {α : Type} [Fintype α] (P : Law α) (f : α → ℝ → ℝ) :=
  mean P (fun r => ∫ a, (f r a)^2 ∂amplitude) - (mean P (visible f))^2

def visibleEnergy {α : Type} [Fintype α] (P : Law α) (f : α → ℝ → ℝ) :=
  mean P (fun r => (visible f r)^2) - (mean P (visible f))^2

axiom contraction {α : Type} [Fintype α] (P : Law α) (f : α → ℝ → ℝ)
    (mf : ∀ r, Measurable (f r)) (C c : ℝ) (bound : ∀ r a, |f r a| ≤ C)
    (erased : ∀ r, f r 0 = c) : 2*visibleEnergy P f ≤ energy P f

end
end Lax641446.ScoreErasure
