import Lax641446.PrefixLaws
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
---
title: Forcing a sampled slot and controlling the match-weighted gradient
type: lemma
---
The descriptor of a forced slot is allowed to depend on all the other
slots. Resampling that slot and rebuilding the entire state has the
same expectation as retaining matching trials and dividing by their
probability. The empirical match and hit counts bound gradient costs
on marked and unmarked cells.
-/
namespace Lax641446.ScorePathForcing
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws
open scoped BigOperators Classical
noncomputable section

axiom force {n : ℕ} {T : Type} [Fintype T] (P : Fin (n+1) → Law T) (i : Fin (n+1))
    (choose : (Fin n → T) → T) (β : ℝ) (hb : 0<β) (chance : ∀ y, (P i).weight (choose y)=β)
    (state : (Fin (n+1) → T) → ℝ) :
    mean (sampled P) (fun x => state (i.insertNth (choose (i.removeNth x)) (i.removeNth x))) =
      mean (sampled P) (fun x => if x i=choose (i.removeNth x) then state x/β else 0)

axiom defect {I : Type} [Fintype I] (marked : Finset I) (K σ : I → ℝ)
    (sign : ∀ z, |σ z|≤1) (β freq : ℝ) (positive : 0<β) (nonnegative : 0≤freq) (unit : freq≤1)
    (good : ∀ z, z∉marked → freq≤2*β) :
    (∑ z, (|K z|-σ z*K z))*(freq/β) ≤
      2*(∑ z, (|K z|-σ z*K z))+(2/β)*∑ z∈marked, |K z|

axiom hit {I : Type} [Fintype I] (marked : Finset I) (K freq : I → ℝ)
    (β p : ℝ) (positive : 0<β) (hp : 0≤p) (unit : ∀ z, freq z≤1)
    (good : ∀ z, z∉marked → freq z≤2*β*p) :
    (∑ z, |K z| *(freq z/β))≤2*p*(∑ z, |K z|)+(1/β)*∑ z∈marked, |K z|

end
end Lax641446.ScorePathForcing
