import Lax641446.DemandSlots

/-!
---
title: A sequential rational choice of the score scales and comparison budgets
type: construction
---
The stage sizes can grow after seeing all earlier query partitions.
The rational replacement rate, scale and smoothing radius at each stage
pay for the marked-cell, projected-gradient and forced comparisons.
-/

namespace Lax641446.ScoreFunding
open Lax641446.DemandSlots
noncomputable section

structure StageChoice where
  replacement : ℚ
  batch : ℕ
  slots : ℕ
  scale : ℚ
  noise : ℚ

def StageChoice.stage (S : StageChoice) : Stage := ⟨S.slots,S.scale⟩

structure Parameters where
  T : ℝ
  stages : ℕ
  modes : ℕ
  degree : ℕ
  p : ℝ
  least : ℝ
  e : ℝ
  Δ : ℝ
  T_pos : 0 < T
  stages_pos : 0 < stages
  modes_pos : 0 < modes
  p_pos : 0 < p
  p_one : p ≤ 1
  least_pos : 0 < least
  e_pos : 0 < e
  delta_pos : 0 < Δ

namespace Parameters
variable (P : Parameters)

def budget := 1/(100*(P.stages:ℝ)*(P.modes+1))
def cap := P.budget*P.e/(4*P.T*(P.stages:ℝ)^2)
def families (J : ℕ) : ℝ := 2*P.modes*2^J
def matchRate (J : ℕ) (S : StageChoice) : ℝ := S.replacement/P.families J
def marked (J : ℕ) (S : StageChoice) : ℝ := min P.p (P.Δ*P.matchRate J S)
def displacement (S : StageChoice) : ℝ := 4*Real.sqrt (S.replacement/(P.p*P.stages))

/-- Bounds for each comparison at its assigned weight. The cumulative
comparison uses the uniform caps on displacement and noise. -/
structure Funded (J : ℕ) (Λ : ℝ) (S : StageChoice) : Prop where
  batch_pos : 0 < S.batch
  fits : 2*S.batch ≤ S.slots
  even : Even S.slots
  large : 4*P.degree ≤ S.slots
  rate_pos : 0 < S.replacement
  rate_half : (S.replacement:ℝ) ≤ 1/2
  rate_error : (S.replacement:ℝ) ≤ P.e
  scale_pos : 0 < S.scale
  scale_one : (S.scale:ℝ) ≤ 1
  scale_lower : 1 ≤ P.p*(S.scale:ℝ)^2*P.stages*S.slots
  scale_upper : P.p*(S.scale:ℝ)^2*P.stages*S.slots ≤ 4
  noise_pos : 0 < S.noise
  displacement_cap : P.displacement S ≤ P.cap
  noise_cap : (S.noise:ℝ) ≤ P.cap
  mark_cost : P.T/(P.marked J S) *
    (P.families J/(S.batch*(P.matchRate J S)*P.least)+2/(S.slots*P.p)) ≤ P.budget
  previous_cost : P.T*P.stages*Λ*(P.displacement S+S.noise) ≤ P.budget
  deletion_cost : P.T*P.stages*Λ*(S.batch*(S.scale:ℝ)+S.noise) ≤ P.budget
  shared_cost : P.T/(P.e*P.p*(S.scale:ℝ)^2)*S.noise ≤ P.budget
  endpoint_cost : P.T/((S.scale:ℝ)*P.Δ/(2:ℝ)^J)*S.noise ≤ P.budget

axiom choose (J : ℕ) (Λ : ℝ) (positive : 0 < Λ) : ∃ S, P.Funded J Λ S

/-- New choices appear first, so the cell count and preceding noise use
only the part of the schedule that has already been fixed. -/
inductive Schedule (cells : List StageChoice → ℕ) (initial : ℚ) : List StageChoice → Prop
  | nil : Schedule cells initial []
  | cons {ss S} : Schedule cells initial ss →
      P.Funded (cells ss)
        (15*(cells ss:ℝ)/(8*((ss.head?.map StageChoice.noise).getD initial:ℚ))) S →
      Schedule cells initial (S::ss)

axiom schedule (cells : List StageChoice → ℕ) (positive : ∀ ss, 0 < cells ss) :
    ∃ (initial : ℚ) (ss : List StageChoice), 0 < initial ∧ (initial:ℝ) ≤ P.cap ∧
      ss.length = P.stages ∧ P.Schedule cells initial ss ∧ Admissible P.p (ss.map StageChoice.stage)

axiom total (P : Parameters) :
    (P.T*P.stages/P.e)*(2*P.stages*P.cap) = P.budget/2 ∧
    (P.stages:ℝ)*(5+2*(P.modes:ℝ))*P.budget < 1

end Parameters
end
end Lax641446.ScoreFunding
