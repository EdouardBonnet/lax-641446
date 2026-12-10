import Lax641446.HistoryNoise
import Lax641446.HistorySplit
import Lax641446.DeletedBackgrounds

/-!
---
title: Separating the current slots from the coarse background
type: construction
---
At a cut in the active history, split off the prefix, the unused
suffix, and the smoothing noise. These variables are independent of the
entire current batch. The coarse lookup is the background score plus
one contribution per slot, computed on the preceding partition.
Deleting any slot has the same background law and leaves its full
primary and trial independent of the background.
-/
namespace Lax641446.CoarseBackground
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.HistoryNoise
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
noncomputable section
open scoped Classical
variable {b k l : ℕ} {M : Tests b}

abbrev Outside (M : Tests b) (k l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) :=
  (World M k l pre × World M k (nextSize k (endSize k l pre) s) post) × Noise k l (pre++s::post)

def outsideLaw (P : Sampler M k) (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (ξ : ℕ → ℝ) :=
  ((worldLaw P l pre).prod (worldLaw P (nextSize k (endSize k l pre) s) post)).prod (noiseLaw k l (pre++s::post) ξ)

def separate (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage)
    (z : World M k l (pre++s::post) × Noise k l (pre++s::post)) :
    Outside M k l pre s post × Batch M k (endSize k l pre) s :=
  let h := Lax641446.HistorySplit.split l pre (s::post) z.1
  (((h.1,h.2.2),z.2),h.2.1)

def prefixNoise (k l : ℕ) : (pre : List Stage) → (s : Stage) → (post : List Stage) →
    Noise k l (pre++s::post) → Noise k l pre
  | [], _, _, z => z.1
  | t::pre, s, post, z => (z.1,prefixNoise k (nextSize k l t) pre s post z.2)

def background (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (B : Score b)
    (z : Outside M k l pre s post) : Score b :=
  B+after old pre pre.length z.1.1+start (nextSize k (endSize k l pre) s) post z.1.2+
    shift old pre pre.length z.1.1 (prefixNoise k l pre s post z.2)

def contribution (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (z : Outside M k l pre s post) (y : Sample M k (2^(endSize k l pre))) : Score b :=
  fun w => s.scale*trialScore (ending old pre z.1.1) y w

axiom independent (P : Sampler M k) (l : ℕ) (pre : List Stage) (s : Stage) (post : List Stage) (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) :
    MeasurePreserving (separate (M:=M) (k:=k) l pre s post)
      ((worldLaw P l (pre++s::post)).prod (noiseLaw k l (pre++s::post) ξ))
      ((outsideLaw P l pre s post ξ).prod (batchLaw P (endSize k l pre) s))

axiom lookup (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (B : Score b)
    (z : World M k l (pre++s::post) × Noise k l (pre++s::post)) :
    let h := separate l pre s post z
    B+after old (pre++s::post) (pre.length+1) z.1+shift old (pre++s::post) pre.length z.1 z.2=
      background old pre s post B h.1+∑ i, contribution old pre s post h.1 (h.2 i)

abbrev One (M : Tests b) (k l : ℕ) (pre : List Stage) := Sample M k (2^(endSize k l pre))
def slotLaw (P : Sampler M k) (l : ℕ) (pre : List Stage) (s : Stage) := sampleLaw P (2^(endSize k l pre)) s.rate s.lower s.upper

def deleted (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage) (B : Score b) {n : ℕ} (cnt : n+1=s.count)
    (i : Fin (n+1)) (z : World M k l (pre++s::post) × Noise k l (pre++s::post)) :
    Score b × One M k l pre :=
  let t := separate l pre s post z
  (background old pre s post B t.1+∑ j : Fin n, contribution old pre s post t.1 (t.2 ((i.succAbove j).cast cnt)),t.2 (i.cast cnt))

def kernel (P : Sampler M k) (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (B : Score b) (ξ : ℕ → ℝ) (n : ℕ) : Measure (Score b) :=
  ((outsideLaw P l pre s post ξ).prod (Lax641446.DeletedBackgrounds.draws n (slotLaw P l pre s))).map
    (fun z => background old pre s post B z.1+∑ j, contribution old pre s post z.1 (z.2 j))

axiom marginal (P : Sampler M k) (old : Names b l) (pre : List Stage) (s : Stage) (post : List Stage)
    (B : Score b) (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) (n : ℕ) (cnt : n+1=s.count) (i : Fin (n+1)) :
    MeasurePreserving (deleted old pre s post B cnt i) ((worldLaw P l (pre++s::post)).prod (noiseLaw k l (pre++s::post) ξ))
      ((kernel P old pre s post B ξ n).prod (slotLaw P l pre s))
end
end Lax641446.CoarseBackground
