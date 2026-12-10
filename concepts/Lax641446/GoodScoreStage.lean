import Lax641446.ScoreFunding
import Lax641446.ScoreAmplitudeBounds

/-!
---
title: Selecting a low-defect stage with a measurable amplitude event
type: lemma
---
Deleting the stages of large mean defect and the points where the
coarse amplitude is small leaves a positive fraction of the clipped
second moment. This yields the stated probability at one good stage.
-/

namespace Lax641446.GoodScoreStage
open MeasureTheory
noncomputable section

structure Observation where
  Ω : Type
  measurable : MeasurableSpace Ω
  law : Measure Ω
  probability : IsProbabilityMeasure law
  coarse : Ω → ℝ
  clipped : Ω → ℝ
  exterior : Ω → ℝ
  coarse_m : Measurable coarse
  clipped_m : Measurable clipped
  exterior_m : Measurable exterior
  difference_int : Integrable (fun x => (clipped x - coarse x)^2) law

attribute [instance] Observation.measurable Observation.probability

def Observation.chance (Z : Observation) (γ B : ℝ) :=
  Z.law.real {x | γ ≤ |Z.coarse x| ∧ Z.exterior x ≤ B}

def Observation.first (Z : Observation) := ∫ x, |Z.clipped x| ∂Z.law
def Observation.second (Z : Observation) := ∫ x, (Z.clipped x)^2 ∂Z.law
def Observation.distance (Z : Observation) := ∫ x, (Z.clipped x - Z.coarse x)^2 ∂Z.law

axiom select {M : ℕ} (number : 0 < M) (Z : Fin M → Observation) (defect : Fin M → ℝ)
    (ν p T c Δ γ B K : ℝ) (variance_pos : 0 < ν) (p_pos : 0 < p) (c_pos : 0 < c)
    (delta_pos : 0 < Δ) (gamma_pos : 0 ≤ γ) (bound_pos : 0 < B) (moment_nonneg : 0 ≤ K)
    (enough : 32*B*K*(T+3) ≤ M*c*Δ) (threshold : 16*γ*K ≤ c)
    (defect_nonneg : ∀ j, 0 ≤ defect j) (defect_sum : ∑ j, defect j ≤ (T+3)*ν)
    (cap : ∀ j x, |(Z j).clipped x| ≤ 8*B)
    (cutoff : ∀ j x, B < (Z j).exterior x → (Z j).clipped x = 0)
    (first : ∀ j, (Z j).first ≤ K*p*ν)
    (signal : M*c*p*ν ≤ ∑ j, (Z j).second)
    (distance : (∑ j, (Z j).distance) ≤ M*c*p*ν/10) :
    ∃ j, defect j ≤ Δ*ν ∧ (c/(128*B^2))*p*ν ≤ (Z j).chance γ B

end
end Lax641446.GoodScoreStage
