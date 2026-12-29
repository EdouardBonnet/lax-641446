import Lax641446.ConditionalWorld

/-!
---
title: One public seed space for ordinary and forced histories
type: construction
---
Add a reserve menu draw to the array used for the two histories.
Ignore this draw in ordinary comparisons. For a forced trial, take
its requested program pair from the reserve, independently of both
histories. Retain the original slot, descriptor and noise measures.
-/
namespace Lax641446.ConditionalHistory
open MeasureTheory Lax641446.GapReduction Lax641446.ScoreHistory Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.ProgramBank Lax641446.ExteriorSelection
open Lax641446.FundedHistory Lax641446.ScoreFunding Lax641446.UniformMixtures
open Lax641446.ConditionalWorld Lax641446.PrimaryScoreLaw Lax641446.ForcedHistory
open Lax641446.FourCalibration Lax641446.ConditionalSlot
noncomputable section
open scoped Classical

abbrev Copies (js : List Stage) := Option (Places js ⊕ Places js)
variable {I : Type} {b : Formula → ℕ} {k : ℕ} (F : Formula) {M : Tests (b F)}
    (V : Menu (Option I) b k) (ix : Mode M → I) {U : Parameters} (H : Plan U k)

def main (z : Seed V (Copies H.history) F) :=
  (history F V ix H.history (fun p => z (some p))).prod
    (Lax641446.HistoryNoise.noiseLaw k 0 H.history H.radius)

def reserve (req : Request M) (z : Row V F) :=
  let j := some (ix (mode req))
  fixedFresh (V.draw j F (z j) false,V.draw j F (z j) true)

def forced (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M)
    (z : Seed V (Copies H.history) F) :=
  let J := 2^(endSize k 0 pre)
  let x := history F V ix H.history (fun p => z (some p))
  let y := reserve F V ix req (z none)
  ((x.prod (pmf (uniform (Fin N) ⟨⟨0,pos⟩⟩)).toMeasure).prod
    ((pmf (uniform (Fin J → Bool) inferInstance)).toMeasure.prod y)).map
      (rebuild pre s post eq slot req)

axiom original [Fintype I] (P : Sampler M k) (h : Correct F V ix P) :
    Lax641446.CumulativeComparison.law H P = mix (main F V ix H)

axiom rebuilt [Fintype I] (P : Sampler M k) (h : Correct F V ix P)
    (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {N : ℕ} (pos : 0<N) (slot : Fin N → Fin s.count) (req : Request M) :
    law H P pre s post eq pos slot req = mix (forced F V ix H pre s post eq pos slot req)

end
end Lax641446.ConditionalHistory
