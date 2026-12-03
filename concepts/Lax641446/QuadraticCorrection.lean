import Lax641446.CompleteRelations
import Lax641446.RankWalk

/-!
---
title: Simultaneous quadratic correction in the matrix directions
type: lemma
---
A quadratic line test with failure probability at most δ squared can be made
exact on every base of every direction in one scalar-invariant set of mass
at least 1−δ. At most a 2δ fraction of the function values is changed.
-/

namespace Lax641446.QuadraticCorrection
open Lax641446.MaskedParity Lax641446.QuadraticLines Lax641446.CleanRelations Lax641446.LineSupport
open scoped Classical BigOperators
noncomputable section

axiom correct {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Lax641446.RankWalk.Model P μ)
    (f : P.space → P.K) (δ : ℝ) (pos : 0 < δ)
    (small : 2*δ+μ < (1/1000)/2)
    (margin : δ+μ < 1-4*(1/1000)-4*δ-2/(Fintype.card P.Kˣ:ℝ))
    (budget : 27*(1/1000)+5*δ < 1) (rare : failure P.directions f ≤ δ^2) :
    ∃ (H : Finset P.space) (f' : P.space → P.K),
      (∀ (a : P.Kˣ) (h : P.space), (a:P.K) • h ∈ H ↔ h∈H) ∧
      eventProb P.directions (fun h => h∉H) ≤ δ ∧
      density (Finset.univ.filter (fun x => f' x ≠ f x)) ≤ 2*δ ∧
      ∀ x, ∀ h∈H, Line f' x h

end
end Lax641446.QuadraticCorrection
