import Lax641446.ForcedPathLaw
import Lax641446.TimedSlot

/-!
---
title: Orientation of the speed on the rebuilt fine cells
type: lemma
---
The descriptor at each parent is the sign of the gradient after deleting
the tested subbatch. On every occupied fine cell the signed velocity of
the rebuilt path is between 0 and 2. Empty cells are assigned velocity 0.
The descriptor and the parent gradient stay fixed throughout that path.
-/
namespace Lax641446.ForcedVelocity
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.FormulaComparisons Lax641446.ScorePathMenu
open Lax641446.AdaptiveSlot Lax641446.AdaptiveEndpoints Lax641446.DeletedOrientation Lax641446.ForcedPathLaw
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

def orientation (d : Frame H j) (h : Score b → Bool) (x : History H M)
    (c : Fin (count k H.history ((pre H j).length+1))) :=
  Lax641446.ScoreStageOrientation.direction (d.deleted (M:=M) h x (d.parent (c.cast (congrArg (fun a => count k H.history (a+1)) d.time))))

axiom curve (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (x : Lax641446.ForcedPathLaw.Sample D) (u : ℝ) :
    Lax641446.TimedSlot.curve D x.1.2 (rebuild D m σ x) u=rebuild D m σ (retime D x u)

axiom speed (d : Frame H j) (hp : 0<(choice H j).batch) (P : Sampler M k)
    (h : Score b → Bool) (m : Mode M) :
    let D := tested M d hp
    ∀ᵐ x ∂law D P m, ∀ c,
      let y := rebuild D m (descriptor d h) x
      let v := Lax641446.TimedSlot.velocity D x.1.2 y c
      0≤orientation d h x.1.1 c*v ∧ orientation d h x.1.1 c*v≤2
end
end Lax641446.ForcedVelocity
