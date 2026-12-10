import Lax641446.CellSmoothing

/-!
---
title: The comparison between successive cell gradients
type: lemma
---
Shifting a parent cell translates all its children together. The
resulting derivative can be computed with either noise level. Comparing
it with the coarse derivative uses the absolute derivative of the parent
density and the same background in both lookup evaluations.
-/
namespace Lax641446.ProjectedGradients
open MeasureTheory Lax641446.CellSmoothing Lax641446.ScoreSmoothing

noncomputable section
variable {n m : ℕ}
def liftCells (π : Fin m → Fin n) (u : Vec n) : Vec m := fun j => u (π j)
def earlier (π : Fin m → Fin n) (η : ℝ) (F : Vec m → ℝ) (v : Vec m) :=
  ∫ r, F (v+liftCells π r) ∂law n η

axiom projection (π : Fin m → Fin n) (η ξ : ℝ) (hη : 0 < η) (hξ : 0 < ξ)
    (F : Vec m → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ v, |F v| ≤ C)
    (u : Vec n) (i : Fin n) :
    gradient η (fun r => smoothed ξ F (liftCells π r)) u i =
      ∑ j, if π j = i then gradient ξ (earlier π η F) (liftCells π u) j else 0

variable {Ω : Type} [MeasurableSpace Ω]
def averaged (μ : Measure Ω) (F : Vec n → Ω → ℝ) (v : Vec n) := ∫ ω, F v ω ∂μ
def cost (μ : Measure Ω) (η : ℝ) (F G : Vec (n+1) → Ω → ℝ) (u : Vec (n+1)) (i : Fin (n+1)) :=
  ∫ b in (-η)..η, |densitySlope η b| * ∫ y : Vec n,
    ∫ ω, |F (u+i.insertNth b y) ω-G (u+i.insertNth b y) ω| ∂μ ∂law n η

axiom comparison (μ : Measure Ω) [IsProbabilityMeasure μ] (η : ℝ) (hη : 0 < η)
    (F G : Vec (n+1) → Ω → ℝ) (mf : Measurable (Function.uncurry F))
    (mg : Measurable (Function.uncurry G)) (C : ℝ) (cf : ∀ v ω, |F v ω| ≤ C)
    (cg : ∀ v ω, |G v ω| ≤ C) (u : Vec (n+1)) (i : Fin (n+1)) :
    |gradient η (averaged μ F) u i-gradient η (averaged μ G) u i| ≤ cost μ η F G u i

def withFine (π : Fin m → Fin n) (F : Vec m → Ω → ℝ) (r : Vec n) (z : Vec m × Ω) :=
  F (liftCells π r+z.1) z.2

def withoutFine (m : ℕ) (G : Vec n → Ω → ℝ) (r : Vec n) (z : Vec m × Ω) := G r z.2

def projectedCost (π : Fin m → Fin (n+1)) (μ : Measure Ω) (η ξ : ℝ)
    (F : Vec m → Ω → ℝ) (G : Vec (n+1) → Ω → ℝ) (u : Vec (n+1)) :=
  ∑ i, cost ((law m ξ).prod μ) η (withFine π F) (withoutFine m G) u i

axiom funded (π : Fin m → Fin (n+1)) (μ : Measure Ω) [IsProbabilityMeasure μ] (η ξ : ℝ)
    (hη : 0 < η) (hξ : 0 < ξ) (F : Vec m → Ω → ℝ) (G : Vec (n+1) → Ω → ℝ)
    (mf : Measurable (Function.uncurry F)) (mg : Measurable (Function.uncurry G)) (C : ℝ)
    (cf : ∀ v ω, |F v ω| ≤ C) (cg : ∀ v ω, |G v ω| ≤ C) (u : Vec (n+1)) :
    (∑ i, |(∑ j, if π j = i then gradient ξ (earlier π η (averaged μ F)) (liftCells π u) j else 0)
       - gradient η (averaged μ G) u i|) ≤ projectedCost π μ η ξ F G u

axiom truth (π : Fin m → Fin (n+1)) (μ : Measure Ω) [IsProbabilityMeasure μ] (η ξ : ℝ)
    (hη : 0 < η) (hξ : 0 < ξ) (j : Fin m) (A B : Ω → ℝ) (mA : Measurable A) (mB : Measurable B)
    (int : Integrable (fun ω => |A ω-B ω|) μ) (u : Vec (n+1)) :
    projectedCost π μ η ξ (fun v ω => A ω+v j) (fun r ω => B ω+r (π j)) u ≤
      ((n+1:ℕ):ℝ)*(15/(8*η))*((∫ ω, |A ω-B ω| ∂μ)+ξ)

end
end Lax641446.ProjectedGradients
