import Lax641446.CumulativeComparison
import Lax641446.FormulaCapture
import Lax641446.FormulaScores

/-!
---
title: A common formula source for resampling and cumulative comparisons
type: theorem
---
Use a single grid for the primary demand, resampling and every
cumulative comparison. The common score source has the two demand tails
and the positive witness bound. A low total lookup cost gives both the
captured amplitude and the squared approximation error at every stage.
-/
namespace Lax641446.FormulaHistory
open MeasureTheory Lax641446.ScoreTestParameters Lax641446.FormulaSchedule Lax641446.FundedHistory
open Lax641446.FormulaDemand Lax641446.GapReduction Lax641446.ComparisonTemplates Lax641446.RoundedScores
open Lax641446.ScoreCapture Lax641446.PrimaryScoreCoordinates Lax641446.DemandTemplate Lax641446.FiniteWeights
noncomputable section

def mass {q : ℕ} (hq : 0<q) (A : Calibration q) :=
  16*T q+A.stages*Lax641446.CumulativeComparison.weight (A.funding hq)

def variance {C : Common} {mix lo up bd : ℝ} {F : Formula} (E : Presentation C mix lo up bd F) {ss : List ℝ}
    (G : Grid E.bits C.queries ss) (h : Score E.bits → Bool) :=
  let z := (Lax641446.FormulaDemand.template E G).average (fun s v => indicator (h (Lax641446.FormulaDemand.score E G s v)))
  z*(1-z)

structure Estimates {q : ℕ} {hq : 0<q} {A : Calibration q} (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (h : Score E.bits → Bool) (ν : ℝ) : Prop where
  signal : ∃ e : Slot (Lax641446.FormulaCapture.halves H.history) ≃ Fin (scales H).length,
    (∀ s, (scales H).get (e s)=(H.history.get s.1).scale) ∧
    capture q*ν≤captured (entry (predicateLaw E.publicSeeds.positive E.publicSeeds.primary))
      (fun v => indicator (h (Lax641446.PrimaryScoreCoordinates.score (scales H) e v)))
  histories : ∀ j : Fin A.stages,
    (∫ x, (indicator (h (Lax641446.FrozenScoreExperiment.score Fin.elim0 H.history 0 x))-
      Lax641446.CumulativeComparison.smoothed H j h x)^2 ∂Lax641446.FrozenScoreExperiment.law E.sampler 0 H.history) ≤ error q*ν/A.stages

axiom components {b a m : ℕ} (hm : 0<m) (S : Fin m → Scheme b a) (i : Fin m)
    (g : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry g)) (nonneg : ∀ x y, 0≤g x y) :
    (S i).raw g≤(combine hm S).raw g

axiom on_grid {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H))
    (fit : Lax641446.ScoreHistory.endSize A.common.queries 0 H.history+Lax641446.ScoreHistory.endSize A.common.queries 0 H.history≤G.coding.arity)
    (room : ∀ j : Fin A.stages, Lax641446.CumulativeComparison.radius H j≤G.coding.radius) :
    ∃ U : Scheme E.bits G.coding.arity, U.bounded G.coding.radius ∧ U.raw (fun _ _ => 1)=mass hq A ∧
      (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun X Y => |X w-Y w|)<2) ∧
      ∀ h : Score E.bits → Bool, Measurable h →
        U.raw (fun X Y => disagree (h X) (h Y))≤T q*variance E G h → Estimates H E h (variance E G h)

axiom family {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) :
    ∃ a R m : ℕ, ∀ {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F),
      ∃ (G : Grid E.bits A.common.queries (scales H)) (U : Scheme E.bits G.coding.arity)
        (D : Lax641446.FormulaScores.Certificate E G U) (fine : 2*G.coding.error*U.raw (fun _ _ => 1)≤1),
        G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ U.raw (fun _ _ => 1)=mass hq A ∧
        (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun X Y => |X w-Y w|)<2) ∧
        (Satisfiable F → Lax641446.TruthSlots.Positive (Lax641446.FormulaScores.source E G U D fine)) ∧
        ∀ h : Score E.bits → Bool, Measurable h →
          U.raw (fun X Y => disagree (h X) (h Y))≤T q*variance E G h → Estimates H E h (variance E G h)

end
end Lax641446.FormulaHistory
