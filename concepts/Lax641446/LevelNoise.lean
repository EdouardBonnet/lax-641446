import Lax641446.HistoryProjection
import Lax641446.GradientAverages

/-!
---
title: Separating the current cell noise from all preceding levels
type: lemma
---
Replace one level of the recursive noise array by an independent vector
at its own radius. This preserves the full noise law. The preceding
displacement stays fixed and the new displacement is its sum with the
entry of the fresh vector at the sampled parent cell.
-/
namespace Lax641446.LevelNoise
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing
noncomputable section
variable {b k : ℕ} {M : Tests b}

def prior {l : ℕ} (old : Names b l) (js : List Stage) (x : World M k l js) (r : Noise k l js) : ℕ → Score b
  | 0 => 0
  | t+1 => shift old js t x r

def redraw (k : ℕ) : (l : ℕ) → (pre post : List Stage) → Vec (2^(endSize k l pre)) →
    Noise k l (pre++post) → Noise k l (pre++post)
  | _, [], [], v, _ => v
  | _, [], _::_, v, r => (v,r.2)
  | l, s::pre, post, v, r => (r.1,redraw k (nextSize k l s) pre post v r.2)
termination_by structural _ pre _ _ _ => pre

axiom law (k l : ℕ) (pre post : List Stage) (ξ : ℕ → ℝ) (pos : ∀ j, 0<ξ j) :
    let η := noiseLaw k l (pre++post) ξ
    let ρ := Lax641446.CellSmoothing.law (2^(endSize k l pre)) (ξ pre.length)
    MeasurePreserving (fun z : Noise k l (pre++post) × Vec (2^(endSize k l pre)) => redraw k l pre post z.2 z.1)
      (η.prod ρ) η

axiom displacement {l : ℕ} (old : Names b l) (pre post : List Stage)
    (x : World M k l (pre++post)) (r : Noise k l (pre++post)) (v : Vec (2^(endSize k l pre))) :
    let q := Lax641446.HistorySplit.split l pre post x
    let r' := redraw k l pre post v r
    prior old (pre++post) x r' pre.length=prior old (pre++post) x r pre.length ∧
    shift old (pre++post) pre.length x r'=prior old (pre++post) x r pre.length + fun w => v (cell (ending old pre q.1) w)

axiom integrated {l : ℕ} (old : Names b l) (pre post : List Stage) (x : World M k l (pre++post))
    (ξ : ℕ → ℝ) (pos : ∀ j, 0<ξ j) (f : Score b → ℝ) (mf : Measurable f) (C : ℝ) (bd : ∀ z, |f z|≤C) :
    let q := Lax641446.HistorySplit.split l pre post x
    let η := noiseLaw k l (pre++post) ξ
    let ρ := Lax641446.CellSmoothing.law (2^(endSize k l pre)) (ξ pre.length)
    (∫ r, f (shift old (pre++post) pre.length x r) ∂η)=
      ∫ r, ∫ v, f (prior old (pre++post) x r pre.length+fun w => v (cell (ending old pre q.1) w)) ∂ρ ∂η

end
end Lax641446.LevelNoise
