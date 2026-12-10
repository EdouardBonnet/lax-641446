import Lax641446.ForcedProjections

/-!
---
title: Resampling the ordinary trial at a distinguished labelled slot
type: lemma
---
The replacement tag and fresh path data at a single slot can be drawn
again after the entire primary array has been fixed. Changing this
trial commutes with restoring the primary coordinates. If the new tag
is a replacement, changing its old amplitude leaves the processed lookup
unchanged.
-/
namespace Lax641446.RedrawnSlot
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.PresentedForcing Lax641446.ExteriorSelection
open Lax641446.RoundedScores Lax641446.PrimaryHistories Lax641446.ForcedHistory
open Lax641446.ScoreCapture Lax641446.FormulaCapture Lax641446.ForcedProjections
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

abbrev Payload (D : Test H M) := Trial M k (2^(endSize k 0 D.pre))
def payloadLaw (D : Test H M) (P : Sampler M k) : Measure (Payload D) :=
  Lax641446.PresentedTrials.trialLaw P (2^(endSize k 0 D.pre)) D.stage.rate D.stage.lower D.stage.upper

def change {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (i : Fin s.count) (x : Lax641446.AdjacentNoise.History M k js) (d : Trial M k (2^(endSize k 0 pre))) :
    Lax641446.AdjacentNoise.History M k js :=
  (x.1,eq.symm ▸ changeTrial 0 pre s post i d (eq ▸ x.2))

def redraw (D : Test H M) (i : Fin D.count) (z : History H M × Payload D) :=
  change D.pre D.stage D.post D.split (D.slot i) z.1 z.2

axiom law (D : Test H M) (P : Sampler M k) (i : Fin D.count) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    MeasurePreserving (redraw D i) (ρ.prod (payloadLaw D P)) ρ

axiom conditional (D : Test H M) (P : Sampler M k) (i : Fin D.count) (x : Labels b k H.history)
    (f : History H M → ℝ) (mf : Measurable f) :
    let ρ := Lax641446.FrozenScoreExperiment.law P 0 H.history
    (∫ z, f (redraw D i (Lax641446.PrimaryHistories.rebuild H.history x z.1,z.2)) ∂ρ.prod (payloadLaw D P)) =
      ∫ y, f (Lax641446.PrimaryHistories.rebuild H.history x y) ∂ρ

def position : (pre : List Stage) → (s : Stage) → (post : List Stage) → Fin s.count → HalfSlot (pre++s::post)
  | [], _, post, i => ⟨(0 : Fin (post.length+1)),i⟩
  | _::pre, s, post, i => let j := position pre s post i; ⟨j.1.succ,j.2⟩
def active {js : List Stage} (pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count) :=
  halvesEquiv (halves js) (.inr (eq.symm ▸ position pre s post i))
def label (D : Test H M) (i : Fin D.count) := active D.pre D.stage D.post D.split (D.slot i)

axiom replaced (D : Test H M) (i : Fin D.count) (y : History H M)
    (x x' : Labels b k H.history) (same : ∀ c, c≠(label D i,true) → x c=x' c)
    (t : Lax641446.ScorePathMenu.Tag M (2^(endSize k 0 D.pre))) (v : Fresh b k)
    (r : Lax641446.HistoryNoise.Noise k 0 H.history) (level : ℕ) :
    let a := fun z => redraw D i (Lax641446.PrimaryHistories.rebuild H.history z y,(some t,v))
    Lax641446.AdjacentNoise.score H.history D.pre.length level (a x,r)=
      Lax641446.AdjacentNoise.score H.history D.pre.length level (a x',r)

def ordinary (D : Test H M) (P : Sampler M k) (g : Score b → Bool) (level : ℕ) (x : Labels b k H.history) :=
  ∫ y, Lax641446.AdjacentNoise.average H D.pre.length level g (Lax641446.PrimaryHistories.rebuild H.history x y)
    ∂Lax641446.FrozenScoreExperiment.law P 0 H.history

axiom projection (D : Test H M) (P : Sampler M k) (sh : D.req=none) (i : Fin D.count)
    (g : Score b → Bool) (mg : Measurable g) (level : ℕ) (F : Finset (Slot (halves H.history))) :
    let μ := Lax641446.PrimaryPresentations.raw (h:=halves H.history) P.primary
    Lax641446.ScoreAmplitudeBounds.basic μ F (label D i) (ordinary D P g level)=
      fun x => (1-D.stage.rate)*Lax641446.ScoreAmplitudeBounds.basic μ F (label D i) (D.value P g level i) x

end
end Lax641446.RedrawnSlot
