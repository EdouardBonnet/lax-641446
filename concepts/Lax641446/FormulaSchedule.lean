import Lax641446.ScoreTestParameters
import Lax641446.FundedHistory

/-!
---
title: A single funded score schedule for the entire formula reduction
type: construction
---
Fix the requested hardness factor first. Choose the capture degree,
clipping parameters, and rare-event inputs before calling the formula
test theorem. Then fix a rational endpoint tolerance, a stage count, and
one rational funding schedule valid for every formula in the family.
-/
namespace Lax641446.FormulaSchedule
open Lax641446.ScoreTestParameters Lax641446.ScoreFunding Lax641446.FundedHistory
noncomputable section

def T (q : ℕ) : ℝ := 100*q
def degree (q : ℕ) := 2048*(100*q)^2
def capture (q : ℕ) : ℝ := (1/4)^(degree q+2)
def firstSignal (q : ℕ) := capture q/4
def error (q : ℕ) := capture q/160000
def clip (q : ℕ) := 1+3200*(T q+1)/capture q
def moment (q : ℕ) := 32*(T q+2)
def gamma (q : ℕ) := firstSignal q/(16*moment q)
def intensity (q : ℕ) := firstSignal q/(128*clip q^2)
def lower (q : ℕ) := intensity q/(8*(T q+1))
def upper (q : ℕ) := 16/gamma q

structure Calibration (q : ℕ) where
  common : Common
  delta : ℚ
  stages : ℕ
  delta_pos : 0 < delta
  stages_pos : 0 < stages
  width_signal : 80*delta/gamma q ≤ intensity q*common.hit/2
  width_error : (upper q*common.hit/common.error+1)*(80*common.modes*delta/gamma q) ≤ 2*lower q*common.hit*(T q+1)
  room : 32*clip q*moment q*(T q+3) ≤ stages*firstSignal q*delta

def Calibration.funding {q : ℕ} (A : Calibration q) (hq : 0 < q) : Parameters where
  T := T q
  stages := A.stages
  modes := A.common.modes
  degree := degree q
  p := A.common.hit
  least := A.common.least
  e := error q
  Δ := A.delta
  T_pos := by unfold T; positivity
  stages_pos := A.stages_pos
  modes_pos := A.common.modes_pos
  p_pos := A.common.hit_pos
  p_one := A.common.hit_one
  least_pos := A.common.least_pos
  e_pos := by unfold error capture; positivity
  delta_pos := by exact_mod_cast A.delta_pos

axiom controls (q : ℕ) (hq : 0 < q) :
    let ρ := 1/(2048*(T q)^2)
    0 < ρ ∧ ρ≤1 ∧ 1≤(degree q:ℝ)*ρ ∧ 0 < error q ∧ 160000*error q ≤ capture q ∧
      1≤clip q ∧ 3200*(T q+1) ≤ clip q*capture q ∧ 0 < gamma q ∧
      16*gamma q*moment q ≤ firstSignal q ∧ 8*lower q*(T q+1) ≤ intensity q

axiom family (q : ℕ) (hq : 0 < q) (mix : ℝ) (hm : 0 < mix) :
    ∃ A : Calibration q, Nonempty (Plan (A.funding hq) A.common.queries) ∧
      ∀ F, Nonempty (Presentation A.common mix (lower q) (upper q) (clip q) F)

axiom width_bounds {q : ℕ} (A : Calibration q) {mix : ℝ} {F : Lax641446.GapReduction.Formula}
    (E : Presentation A.common mix (lower q) (upper q) (clip q) F) :
    16/gamma q ≤ E.M.upper ∧ 8*E.M.lower*(T q+1) ≤ intensity q ∧
      80*A.delta/gamma q ≤ intensity q*E.M.p/2 ∧
      (E.M.upper*E.M.p/E.M.error+1)*((16*(Fintype.card (Lax641446.WidthThreshold.Vertical E.M):ℝ)+
        80*(Fintype.card (Lax641446.WidthThreshold.Ordered E.M):ℝ))*A.delta/gamma q) ≤ 2*E.M.lower*E.M.p*(T q+1)

end
end Lax641446.FormulaSchedule
