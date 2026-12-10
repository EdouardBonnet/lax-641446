import Lax641446.ComparisonTemplates
import Lax641446.AnalyticSoundness

/-!
---
title: Combining the formula demand with local comparison measures
type: construction
---
The demand and both endpoints use one grid and its executable enumeration
of semantic keys. Summing the comparison measures preserves their costs.
The formula's verified field witness and the funded schedule supply the
remaining demand requirements of the positive score interface.
-/
namespace Lax641446.FormulaScores
open MeasureTheory Lax641446.RoundedScores Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.FormulaDemand
open Lax641446.GapReduction Lax641446.ComparisonTemplates
noncomputable section

variable {C : Common} {mix lo up bd : ℝ} {F : Formula} {ss : List ℝ}
structure Certificate (E : Presentation C mix lo up bd F) (G : Grid E.bits C.queries ss) (U : Scheme E.bits G.coding.arity) : Prop where
  norm : Lax641446.FiniteWeights.total (Lax641446.FormulaDemand.template E G).experiment.law=1
  seeds : ∀ s, (Lax641446.FormulaDemand.template E G).seed s = 1/(E.publicSeeds.count^ss.length:ℕ)
  demand_measurable : ∀ s, Measurable (Lax641446.FormulaDemand.score E G s)
  pair_measurable : ∀ side s, Measurable (U.score side s)
  demand_key : ∀ s v, G.coding.round (Lax641446.FormulaDemand.score E G s v) = (Lax641446.FormulaDemand.template E G).result s v
  pair_key : ∀ s v, finProdFinEquiv (G.coding.round (U.score false s v),G.coding.round (U.score true s v)) =
    (Lax641446.ComparisonTemplates.template G.coding U).result s v
  demand_local : ∀ s, ∀ᵐ v ∂(Lax641446.FormulaDemand.template E G).law ((Lax641446.FormulaDemand.template E G).pattern s),
    G.coding.Local (Lax641446.FormulaDemand.score E G s v)
  pair_local : ∀ s, ∀ᵐ v ∂U.law (U.pattern s), G.coding.Local (U.score false s v) ∧ G.coding.Local (U.score true s v)
  cost_integrable : ∀ s w, Integrable (fun v => |U.score false s v w-U.score true s v w|) (U.law (U.pattern s))

axiom certify (E : Presentation C mix lo up bd F) (G : Grid E.bits C.queries ss) (U : Scheme E.bits G.coding.arity)
    (bound : U.bounded G.coding.radius) : Certificate E G U

def source (E : Presentation C mix lo up bd F) (G : Grid E.bits C.queries ss) (U : Scheme E.bits G.coding.arity)
    (data : Certificate E G U) (budget : 2*G.coding.error*U.raw (fun _ _ => 1) ≤ 1) : Source where
  bits := E.bits
  keys := G.keys
  two := G.two
  coding := G.coding
  demand := Lax641446.FormulaDemand.template E G
  comparison := Lax641446.ComparisonTemplates.template G.coding U
  norm := data.norm
  seedScale := E.publicSeeds.count^ss.length
  positive := pow_pos E.publicSeeds.positive _
  seeds s _ := (data.seeds s).symm.le
  demandScore := Lax641446.FormulaDemand.score E G
  first := U.score false
  second := U.score true
  demand_measurable := data.demand_measurable
  first_measurable := data.pair_measurable false
  second_measurable := data.pair_measurable true
  demand_key s := Filter.Eventually.of_forall (data.demand_key s)
  pair_key s := Filter.Eventually.of_forall (data.pair_key s)
  fine := G.fine
  budget := budget
  demand_local := data.demand_local
  comparison_local := data.pair_local
  integrable_cost w s := data.cost_integrable s w

axiom positive {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    (E : Presentation A.common mix (lower q) (upper q) (clip q) F) (G : Grid E.bits A.common.queries (scales H))
    (U : Scheme E.bits G.coding.arity) (data : Certificate E G U) (budget : 2*G.coding.error*U.raw (fun _ _ => 1) ≤ 1)
    (sat : Satisfiable F)
    (cost : ∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun B B' => |B w-B' w|) ≤ 4) :
    Lax641446.TruthSlots.Positive (source E G U data budget)

end
end Lax641446.FormulaScores
