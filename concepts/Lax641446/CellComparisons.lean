import Lax641446.NamedComparison
import Lax641446.VariationMeasure

/-!
---
title: Numerical comparisons for the variation on selected cells
type: construction
---
Use the absolute derivative of the cell noise on the tested coordinate
and ordinary independent noise on all other coordinates. A sampled
history determines the base score, the active cells and the cell of
each assignment. Comparing the two opposite values in every active
coordinate pays exactly the probability of marking the witness cell.
-/
namespace Lax641446.CellComparisons
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ComparisonTemplates
open Lax641446.CellSmoothing Lax641446.FiniteWeights
open scoped Classical
noncomputable section
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤

structure State (b a n : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  names : Ω → Names b a
  names_m : Measurable names
  base : Ω → Score b
  base_m : Measurable base
  cell : Ω → Assignment b → Fin (n+1)
  cell_m : ∀ w, Measurable (fun x => cell x w)
  active : Fin (n+1) → Set Ω
  active_m : ∀ i, MeasurableSet (active i)
  local_rows : ∀ x w v, restrictBits (names x) w=restrictBits (names x) v →
    base x w=base x v ∧ cell x w=cell x v

variable {b a n : ℕ} {Ω : Type} [MeasurableSpace Ω]

def State.adjust (X : State b a n Ω) (x : Ω) (v : Vec (n+1)) : Score b :=
  fun w => X.base x w+v (X.cell x w)

def State.ends (X : State b a n Ω) (i : Fin (n+1)) (side : Bool) (z : Ω × ℝ × Vec n) :=
  X.adjust z.1 (i.insertNth (if side then -z.2.1 else z.2.1) z.2.2)

def State.measure (X : State b a n Ω) (ξ : ℝ) (i : Fin (n+1)) :=
  (X.law.restrict (X.active i)).prod ((Lax641446.VariationMeasure.half ξ).prod (Lax641446.CellSmoothing.law n ξ))

def State.variation (X : State b a n Ω) (ξ : ℝ) (h : Score b → Bool) :=
  ∑ i : Fin (n+1), ∫ x in X.active i, |gradient ξ (fun v => indicator (h (X.adjust x v))) 0 i| ∂X.law

axiom realized (X : State b a n Ω) (ξ : ℝ) (pos : 0<ξ) (R : ℕ) (room : ∀ᵐ x ∂X.law, ∀ w, |X.base x w|+ξ≤R) :
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)≤(n+1:ℕ)*(15/(8*ξ)) ∧
    (∀ g : Score b → Score b → ℝ, Measurable (Function.uncurry g) →
      (∀ i, Integrable (fun z => g (X.ends i false z) (X.ends i true z)) (X.measure ξ i)) →
      S.raw g = ∑ i, ∫ z, g (X.ends i false z) (X.ends i true z) ∂X.measure ξ i) ∧
    (∀ w, S.raw (fun A B => |A w-B w|)=X.law.real {x | x∈X.active (X.cell x w)}) ∧
    ∀ h : Score b → Bool, Measurable h → X.variation ξ h ≤ S.raw (fun A B => disagree (h A) (h B))

end
end Lax641446.CellComparisons
