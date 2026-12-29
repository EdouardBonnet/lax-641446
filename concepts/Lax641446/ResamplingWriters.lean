import Lax641446.ComparisonWriters
import Lax641446.ResamplingTemplate

/-!
---
title: Polynomial-time sampler for the resampling comparison
type: construction
---
A single seed enumerates one flag and two public draws for each
primary slot. The second endpoint takes a fresh program exactly when
the flag is 0. The complete pattern consists of this mask and the two
tuples of Boolean truth tables.
-/
namespace Lax641446.ResamplingWriters
open Lax641446.KeyWriters Lax641446.GapReduction Lax641446.ScoreCells
open Lax641446.DemandWriters Lax641446.ComparisonWriters Lax641446.ResamplingTemplate

axiom sampler {k a R m h : ℕ} (D : Draws k) (ss : List ℝ) (B : Reader a (2*R*m+1)) (hm : 0<m)
    (hh : 0<h) (fit : ss.length*k≤a) (W : ℕ) :
    ∃ S : Samples a R m, ∀ {b d : ℕ} (hd : 0<d) (draw : Fin d → Program b k) (x : BitString),
      Lax641446.DemandWriters.Reads D x draw →
      Lax641446.ComparisonWriters.Reads S x (scheme (coding B hm b) ss hh hd draw fit W)

end Lax641446.ResamplingWriters
