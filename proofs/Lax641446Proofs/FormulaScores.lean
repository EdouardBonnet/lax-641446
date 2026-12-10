import Lax641446.FormulaScores
import Lax641446Proofs.ComparisonTemplates

namespace Lax641446Proofs.FormulaScores
open MeasureTheory Lax641446.RoundedScores Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.FormulaDemand
open Lax641446.GapReduction Lax641446.ComparisonTemplates Lax641446.PrimitiveFamily
open Lax641446.FormulaScores
noncomputable section

/--
---
conclusion: Lax641446.FormulaScores.certify
---
The demand seed count gives the exact common seed weight. Its local
tables and the two comparison tables give the same semantic keys at
every numerical draw. Their support bounds supply integrable witness costs.
-/
theorem certify {C : Common} {mix lo up bd : ℝ} {F : Formula} {ss : List ℝ}
    (E : Presentation C mix lo up bd F) (G : Grid E.bits C.queries ss) (U : Scheme E.bits G.coding.arity)
    (bound : U.bounded G.coding.radius) : Certificate E G U := by
  have count := Lax641446Proofs.DemandTemplate.counts G.coding ss E.publicSeeds.positive E.publicSeeds.primary G.fit
  have demand := Lax641446Proofs.DemandTemplate.local_score G.coding ss E.publicSeeds.primary G.fit G.room
  have cmp := Lax641446Proofs.ComparisonTemplates.support G.coding U bound
  exact ⟨count.2.2.2.2.2,count.2.2.2.2.1,fun s => (demand (Lax641446.DemandTemplate.decodeSeed E.publicSeeds.count ss.length s)).1,
    cmp.1,Lax641446Proofs.DemandTemplate.key G.coding ss E.publicSeeds.positive E.publicSeeds.primary G.fit,
    Lax641446Proofs.ComparisonTemplates.joint_keys G.coding U,
    fun s => (demand (Lax641446.DemandTemplate.decodeSeed E.publicSeeds.count ss.length s)).2,cmp.2.1,cmp.2.2⟩

/--
---
conclusion: Lax641446.FormulaScores.positive
---
Use the formula's quadratic field oracle in the positive score interface.
Its masked assignment passes the actual bit tests. The hit probability
equals the one funding the stages, and the numerical demand recovers
the repeated primary law at every assignment.
-/
theorem positive {mix : ℝ} {F : Formula} {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    (E : Presentation A.common mix (lower q) (upper q) (clip q) F) (G : Grid E.bits A.common.queries (scales H))
    (U : Scheme E.bits G.coding.arity) (data : Certificate E G U) (budget : 2*G.coding.error*U.raw (fun _ _ => 1) ≤ 1)
    (sat : Satisfiable F)
    (cost : ∀ w, Perfect E.D w → U.raw (fun B B' => |B w-B' w|) ≤ 4) :
    Lax641446.TruthSlots.Positive (source E G U data budget) := by
  obtain ⟨f,lines,ordinary⟩ := E.yes sat
  let w := E.D.questions.encode E.D.walk.bit f
  have honest : Perfect E.D w := by
    refine ⟨E.D.questions.parity E.D.walk.bit f lines,?_⟩
    intro j e pos
    apply Lax641446.FieldQuestions.encode_accepts _ _ E.D.walk.nontrivial_bit _ f e
    revert e
    exact Fin.cases (Lax641446.FieldQuestions.line_accepts _ f lines) (fun j e _ => ordinary j e) j
  have rate : (system E.D).honest^A.common.length = A.common.hit := by
    rw [←E.hit_eq,Lax641446.ExteriorSelection.Tests.p,E.source,E.length_eq]
  refine ⟨E.D,f,A.common.length,Lax641446.FrozenScoreExperiment.stages H.history,lines,fun j e _ => ordinary j e,?_,?_,cost w honest⟩
  · exact (congrArg (fun p => Lax641446.DemandSlots.Admissible p (Lax641446.FrozenScoreExperiment.stages H.history)) rate).mpr (Lax641446Proofs.FundedHistory.stages H).2.1
  · exact Lax641446Proofs.FormulaDemand.law E G

end
end Lax641446Proofs.FormulaScores
