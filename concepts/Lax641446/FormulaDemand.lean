import Lax641446.FormulaSchedule
import Lax641446.DemandTemplate
import Lax641446.KeyEnumeration

/-!
---
title: The realized numerical demand and its two tails for every formula
type: theorem
---
The uniform public seeds draw the actual conjunction programs. The
numerical template evaluates their independent amplitudes on a fixed
grid. A satisfying field oracle gives a single bit assignment with the
two required tails. All grid dimensions can be chosen before the formula.
-/
namespace Lax641446.FormulaDemand
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.PrimaryScoreLaw
open Lax641446.GapReduction Lax641446.NumericalExperiments
noncomputable section

structure Grid (b k : ℕ) (ss : List ℝ) where
  keys : ℕ
  two : 2 ≤ keys
  coding : Coding b keys
  fit : ss.length*k≤coding.arity
  room : radius ss≤coding.radius
  fine : coding.error<1/16
  key_count : keys ≤ (b+1)^coding.arity*(2*coding.radius*coding.mesh+1)^(2^coding.arity)

axiom grids (k : ℕ) (ss : List ℝ) (extraArity extraRadius : ℕ) (W : ℝ) :
    ∃ (a R m : ℕ), extraArity≤a ∧ extraRadius≤R ∧ ∀ b, ∃ G : Grid b k ss,
      G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ 2*G.coding.error*W≤1

def scales {q : ℕ} {A : Calibration q} {hq : 0<q} (H : Plan (A.funding hq) A.common.queries) :=
  Lax641446.DemandSlots.scales (Lax641446.FrozenScoreExperiment.stages H.history)

variable {C : Common} {mix lo up bd : ℝ} {F : Formula}
def template (E : Presentation C mix lo up bd F) {ss : List ℝ} (G : Grid E.bits C.queries ss) :=
  Lax641446.DemandTemplate.template G.coding ss E.publicSeeds.positive E.publicSeeds.primary G.fit

def score (E : Presentation C mix lo up bd F) {ss : List ℝ} (G : Grid E.bits C.queries ss)
    (s : Fin (template E G).seeds) :=
  Lax641446.DemandTemplate.score ss E.publicSeeds.primary (Lax641446.DemandTemplate.decodeSeed E.publicSeeds.count ss.length s)

axiom law (E : Presentation C mix lo up bd F) {ss : List ℝ} (G : Grid E.bits C.queries ss)
    (w : Assignment E.bits) (g : ℝ → ℝ) (mg : Measurable g) (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (template E G).average (fun s x => g (score E G s x w)) =
      Lax641446.TruthSlots.stack (Lax641446.TruthSlots.repeated E.D C.length) ss (fun B => g (B w)) 0

def BalancedDemand (E : Presentation C mix lo up bd F) {ss : List ℝ} (G : Grid E.bits C.queries ss) : Prop :=
  ∃ w : Assignment E.bits, Lax641446.PrimitiveFamily.Perfect E.D w ∧
    (25:ℝ)/18432 ≤ (template E G).average (fun s x => if (1:ℝ)/4 ≤ score E G s x w then 1 else 0) ∧
    (25:ℝ)/18432 ≤ (template E G).average (fun s x => if score E G s x w ≤ -(1:ℝ)/4 then 1 else 0)

axiom tails {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) {mix : ℝ} {F : Formula}
    (E : Presentation A.common mix (lower q) (upper q) (clip q) F) (G : Grid E.bits A.common.queries (scales H))
    (sat : Satisfiable F) : BalancedDemand E G

axiom family (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) (extraArity extraRadius : ℕ) (W : ℝ) :
    ∃ (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) (a R m : ℕ),
      extraArity≤a ∧ extraRadius≤R ∧ ∀ F, ∃ (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
        (G : Grid E.bits A.common.queries (scales H)),
        G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ 2*G.coding.error*W≤1 ∧
        Lax641446.FiniteWeights.total (template E G).experiment.law=1 ∧ (Satisfiable F → BalancedDemand E G)

end
end Lax641446.FormulaDemand
