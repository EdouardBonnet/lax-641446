import Lax641446.NamedComparison
import Lax641446.ProjectedGradients
import Lax641446.VariationMeasure

/-!
---
title: Numerical comparison of coarse and refined cell gradients
type: construction
---
Two scores on a shared local history use the same parent shift. The
updated score also receives independent noise on the refined cells.
The finite comparison of their answer tables controls the expected
sum of the gradient errors at the parent cells.
-/
namespace Lax641446.ProjectionComparisons
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ComparisonTemplates
open Lax641446.CellSmoothing Lax641446.ProjectedGradients Lax641446.FiniteWeights
noncomputable section
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤

structure State (b a n m : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  names : Ω → Names b a
  names_m : Measurable names
  fine : Ω → Score b
  coarse : Ω → Score b
  fine_m : Measurable fine
  coarse_m : Measurable coarse
  cell : Ω → Assignment b → Fin m
  cell_m : ∀ w, Measurable (fun x => cell x w)
  parent : Fin m → Fin (n+1)
  rows : ∀ x w v, restrictBits (names x) w=restrictBits (names x) v →
    fine x w=fine x v ∧ coarse x w=coarse x v ∧ cell x w=cell x v

variable {b a n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
def State.child (X : State b a n m Ω) (x : Ω) (v : Vec m) : Score b := fun w => X.fine x w+v (X.cell x w)
def State.old (X : State b a n m Ω) (x : Ω) (r : Vec (n+1)) : Score b := fun w => X.coarse x w+r (X.parent (X.cell x w))

abbrev Noises (n m : ℕ) := ℝ × Vec n × Vec m
def noise (n m : ℕ) (η ξ : ℝ) := (Lax641446.VariationMeasure.full η).prod ((law n η).prod (law m ξ))
def State.ends (X : State b a n m Ω) (i : Fin (n+1)) (side : Bool) (z : Ω × Noises n m) : Score b :=
  let r := i.insertNth (α:=fun _ => ℝ) z.2.1 z.2.2.1
  if side then X.old z.1 r else X.child z.1 (liftCells X.parent r+z.2.2.2)

def State.error (X : State b a n m Ω) (η ξ : ℝ) (h : Score b → Bool) (x : Ω) :=
  ∑ i, |(∑ j, if X.parent j=i then gradient ξ (earlier X.parent η (fun v => indicator (h (X.child x v)))) 0 j else 0)
          -gradient η (fun r => indicator (h (X.old x r))) 0 i|

axiom realized (X : State b a n m Ω) (η ξ : ℝ) (hp : 0<η) (hq : 0<ξ) (R : ℕ)
    (room : ∀ᵐ x ∂X.law, ∀ w, max |X.fine x w| |X.coarse x w|+η+ξ≤R) :
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)=(n+1:ℕ)*(15/(8*η)) ∧
      (∀ w, S.raw (fun A B => |A w-B w|)≤(n+1:ℕ)*(15/(8*η))*((∫ x, |X.fine x w-X.coarse x w| ∂X.law)+ξ)) ∧
      ∀ h : Score b → Bool, Measurable h → (∫ x, X.error η ξ h x ∂X.law)≤S.raw (fun A B => disagree (h A) (h B))

end
end Lax641446.ProjectionComparisons
