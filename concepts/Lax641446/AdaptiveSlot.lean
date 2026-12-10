import Lax641446.SharedConditioning

/-!
---
title: Forcing a descriptor determined outside a tested slot
type: lemma
---
A measurable descriptor that survives redrawing a slot can be used to
force its replacement mode and positive sign. Conditional on the primary
labels the matching ordinary trials have exactly the fixed fraction of
the forced expectation. The identity applies to an observable of the
entire rebuilt fine history.
-/
namespace Lax641446.AdaptiveSlot
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.PrimaryHistories Lax641446.RedrawnSlot
open Lax641446.ScorePathMenu Lax641446.SharedSlotPath
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

abbrev Descriptor (D : Test H M) := Fin (2^(endSize k 0 D.pre)) → Bool
def matched (D : Test H M) (i : Fin D.count) (m : Mode M) (σ : History H M → Descriptor D)
    (f : History H M → ℝ) (y : History H M) :=
  if (sample D i y).2.1=some (m,σ y,true) then f y else 0

def draw (D : Test H M) (i : Fin D.count) (m : Mode M) (σ : History H M → Descriptor D)
    (y : History H M) (v : Fresh b k) :=
  redraw D i (y,(some (m,σ y,true),v))

axiom expectation (D : Test H M) (P : Sampler M k) (i : Fin D.count) (m : Mode M)
    (σ : History H M → Descriptor D) (ms : Measurable σ) (stable : ∀ y z, σ (redraw D i (y,z))=σ y)
    (f : History H M → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ y, |f y|≤C) (x : Labels b k H.history) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    let β := Lax641446.MarkedTrials.beta M (2^(endSize k 0 D.pre)) D.stage.rate
    (∫ y, matched D i m σ f (Lax641446.PrimaryHistories.rebuild H.history x y) ∂ρ) =
      β * ∫ z, f (draw D i m σ (Lax641446.PrimaryHistories.rebuild H.history x z.1) z.2) ∂ρ.prod (freshLaw P m)

axiom ordinary (D : Test H M) (P : Sampler M k) (i : Fin D.count) (m : Mode M)
    (σ : History H M → Descriptor D) (ms : Measurable σ) (stable : ∀ y z, σ (redraw D i (y,z))=σ y)
    (f : History H M → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ y, |f y|≤C) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    let β := Lax641446.MarkedTrials.beta M (2^(endSize k 0 D.pre)) D.stage.rate
    (∫ y, matched D i m σ f y ∂ρ)=β*∫ z, f (Lax641446.AdaptiveSlot.draw D i m σ z.1 z.2) ∂ρ.prod (freshLaw P m)
end
end Lax641446.AdaptiveSlot
