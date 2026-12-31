import Lax641446.ConditionalHistory
import Lax641446Proofs.ConditionalWorld

namespace Lax641446Proofs.ConditionalHistory
open MeasureTheory Lax641446.GapReduction Lax641446.ScoreHistory Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.ProgramBank Lax641446.ExteriorSelection
open Lax641446.FundedHistory Lax641446.ScoreFunding Lax641446.UniformMixtures
open Lax641446.ConditionalWorld Lax641446.PrimaryScoreLaw Lax641446.ForcedHistory
open Lax641446.FourCalibration Lax641446.ConditionalSlot Lax641446.ConditionalHistory
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem left {I X Y : Type} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : I → Measure Y) [∀ i, IsFiniteMeasure (ν i)] :
    μ.prod (mix ν) = mix (fun i => μ.prod (ν i)) := by
  have h := Lax641446.UniformMixtures.prod (fun _ : Unit => μ) ν
  rw [UniformMixtures.const] at h
  apply h.trans
  apply (UniformMixtures.reindex (Equiv.prodComm Unit I) (fun p => μ.prod (ν p.1))).trans
  exact ConditionalSlot.fst (fun i => μ.prod (ν i))

variable {I : Type} {b : Formula → ℕ} {k : ℕ} (F : Formula) {M : Tests (b F)}
    (V : Menu (Option I) b k) (ix : Mode M → I) {U : Parameters} (H : Plan U k)

def split (js : List Stage) : Seed V (Copies js) F ≃
    Seed V (Places js ⊕ Places js) F × Row V F :=
  (Equiv.piOptionEquivProd (β:=fun _ : Copies js => Row V F)).trans (Equiv.prodComm _ _)

instance resProb (req : Request M) (z : Row V F) : IsProbabilityMeasure (reserve F V ix req z) := by
  unfold reserve
  infer_instance

theorem reserveLaw [Fintype I] (P : Sampler M k) (h : Correct F V ix P) (req : Request M) :
    freshLaw P (mode req) = mix (reserve F V ix req) := by
  let j := some (ix (mode req))
  have eq := h.2 (mode req)
  dsimp only at eq
  rw [freshLaw,←eq,ConditionalSlot.atomic (V.pos j F),ConditionalSlot.fixed]
  exact (ConditionalSlot.project (fun i => V.n i F) (fun i => V.pos i F) j
    (fun t => fixedFresh (V.draw j F t false,V.draw j F t true))).symm

/--
---
conclusion: Lax641446.ConditionalHistory.original
---
Condition the frozen and live parts on their array of public draws.
The noise remains independent. Adjoining an unused reserve coordinate
preserves the average because its measure is uniform.
-/
theorem original [Fintype I] (P : Sampler M k) (h : Correct F V ix P) :
    Lax641446.CumulativeComparison.law H P = mix (main F V ix H) := by
  let : Nonempty (Row V F) := ⟨fun i => ⟨0,V.pos i F⟩⟩
  let η := Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius
  have positive := fun i => ((Lax641446.FundedHistory.stages H).2.2.2 i).1
  have : IsProbabilityMeasure η := (Lax641446.HistoryNoise.support (M:=M) k 0 H.history H.radius positive).1
  change (Lax641446.FrozenScoreExperiment.law P 0 H.history).prod η = _
  rw [Lax641446.ConditionalWorld.frozen F V ix P h,ConditionalSlot.fixed]
  exact (ConditionalSlot.fst (J:=Row V F) (fun z => (history F V ix H.history z).prod η)).symm.trans
    (UniformMixtures.reindex (split F V H.history).symm (main F V ix H))

/--
---
conclusion: Lax641446.ConditionalHistory.rebuilt
---
Project the independent reserve draw to the requested mode. This
gives the fresh pair with its prescribed coupling. The choice of
slot and descriptor is independent, and the measurable rebuilding
map commutes with the finite average.
-/
theorem rebuilt [Fintype I] (P : Sampler M k) (h : Correct F V ix P)
    (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M) :
    law H P pre s post eq pos slot req = mix (forced F V ix H pre s post eq pos slot req) := by
  have mr := (Lax641446.ForcedHistory.distribution H P pre s post eq pos slot req).1.measurable
  rw [law,Lax641446.ForcedHistory.trialLaw,Lax641446.ConditionalWorld.frozen F V ix P h,
    reserveLaw F V ix P h,ConditionalSlot.fixed,left,Lax641446.UniformMixtures.prod,UniformMixtures.map _ mr]
  exact UniformMixtures.reindex (split F V H.history).symm (forced F V ix H pre s post eq pos slot req)

end
end Lax641446Proofs.ConditionalHistory
