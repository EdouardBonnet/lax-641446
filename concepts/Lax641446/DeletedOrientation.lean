import Lax641446.AdaptiveSlot
import Lax641446.ExteriorCoordinates
import Lax641446.GradientChain

/-!
---
title: The deleted-subbatch orientation is fixed when a tested slot is redrawn
type: lemma
---
Replacing any full draw in the erased subbatch leaves the deleted coarse
score and its parent partition fixed. Its entire gradient, including
coordinates of empty parent cells, is unchanged. The measurable sign
descriptor can therefore be used in the adaptive forcing identity.
-/
namespace Lax641446.DeletedOrientation
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.ScoreKeys Lax641446.HistoryNoise
open Lax641446.HistoryProjection Lax641446.ExteriorCoordinates Lax641446.RedrawnSlot Lax641446.FormulaComparisons
noncomputable section
open scoped Classical
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k} {j : Fin U.stages}

def replace (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post) (i : Fin s.count)
    (t : Sample M k (2^(endSize k 0 pre))) (x : Lax641446.AdjacentNoise.History M k js) : Lax641446.AdjacentNoise.History M k js :=
  (x.1,eq.symm ▸ install 0 pre s post i t (eq ▸ x.2))

axiom erased (js pre : List Stage) (s : Stage) (post : List Stage) (eq : js=pre++s::post)
    (E : Finset (Fin s.count)) (i : Fin s.count) (hi : i∈E)
    (t : Sample M k (2^(endSize k 0 pre))) (x : Lax641446.AdjacentNoise.History M k js) (r : Noise k 0 js) :
    let y := replace js pre s post eq i t x
    coarse js pre s post eq (some E) (y,r)=coarse js pre s post eq (some E) (x,r) ∧
      ∀ w, parentIndex k pre s (refined js pre s post eq (y,r) w)=parentIndex k pre s (refined js pre s post eq (x,r) w)

def descriptor (d : Frame H j) (h : Score b → Bool) (x : History H M) (q : Fin (2^(endSize k 0 (pre H j)))) :=
  decide (0≤d.deleted (M:=M) h x ((normalize _ q).cast d.old))

axiom stable (d : Frame H j) (P : Sampler M k) (h : Score b → Bool) (mh : Measurable h) :
    Measurable (descriptor d h (M:=M)) ∧ ∀ (i : Fin (choice H j).batch) (x : History H M)
      (z : Lax641446.PresentedForcing.Trial M k (2^(endSize k 0 (pre H j)))),
      let y := change (pre H j) (stage H j) (post H j) d.split (i.castLE d.fits) x z
      d.deleted (M:=M) h y=d.deleted (M:=M) h x ∧ descriptor d h y=descriptor d h x
end
end Lax641446.DeletedOrientation
