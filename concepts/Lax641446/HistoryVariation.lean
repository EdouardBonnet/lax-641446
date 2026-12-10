import Lax641446.CumulativeComparison
import Lax641446.CellComparisons

/-!
---
title: Cell variation along the funded score history
type: construction
---
Number every level of the actual sequence of query partitions. A cell
of the terminal list determines its ancestor at any requested level.
Starting with the updated score and preceding noises gives the variation
comparison for that level. At the final level its truth cost is one.
-/
namespace Lax641446.HistoryVariation
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights
noncomputable section

def sizeAt (k : ℕ) : ℕ → List Stage → ℕ → ℕ
  | l, [], _ => l
  | l, _::_, 0 => l
  | l, s::js, t+1 => sizeAt k (nextSize k l s) js t
termination_by structural _ js _ => js

def levelNames {b k : ℕ} {M : Tests b} : {l : ℕ} → Names b l → (js : List Stage) → (t : ℕ) → World M k l js → Names b (sizeAt k l js t)
  | _, old, [], _, _ => old
  | _, old, _::_, 0, _ => old
  | _, old, _::js, t+1, x => levelNames (nextNames old x.1) js t x.2

def project (k : ℕ) : (l : ℕ) → (js : List Stage) → (t : ℕ) → Fin (2^(endSize k l js)) → Fin (2^(sizeAt k l js t))
  | _, [], _, z => z
  | l, s::js, 0, z => prefixCell k l (s::js) z
  | l, s::js, t+1, z => project k (nextSize k l s) js t z

axiom ancestor {b k l : ℕ} {M : Tests b} (old : Names b l) (js : List Stage) (t : ℕ) (x : World M k l js) (w : Assignment b) :
    project k l js t (cell (ending old js x) w)=cell (levelNames old js t x) w

variable {b k : ℕ} {M : Tests b} {U : Parameters}
def cells (H : Plan U k) (j : ℕ) := 2^(sizeAt k 0 H.history (j+1))
def index (H : Plan U k) (j : ℕ) : Fin (cells H j) ≃ Fin (cells H j-1+1) :=
  finCongr (by have h : 0<cells H j := Nat.pow_pos (by decide); omega)
def label (H : Plan U k) (j : ℕ) (z : WorldPair M k H.history) (w : Assignment b) :=
  index H j (cell (levelNames Fin.elim0 H.history (j+1) z.1.2) w)
def adjust (H : Plan U k) (j : ℕ) (z : WorldPair M k H.history) (v : Lax641446.CellSmoothing.Vec (cells H j-1+1)) :
    Score b := fun w => second H.history j z w + v (label H j z w)

def variation (H : Plan U k) (P : Sampler M k) (j : ℕ) (mark : Fin (cells H j-1+1) → Set (WorldPair M k H.history))
    (h : Score b → Bool) := ∑ i, ∫ z in mark i, |Lax641446.CellSmoothing.gradient (H.radius (j+1))
      (fun v => indicator (h (adjust H j z v))) 0 i| ∂law H P

axiom stage (H : Plan U k) (P : Sampler M k) (j : ℕ) (mark : Fin (cells H j-1+1) → Set (WorldPair M k H.history))
    (mm : ∀ i, MeasurableSet (mark i)) (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H j⌉₊:ℝ)+H.radius (j+1)≤R) :
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)≤cells H j*(15/(8*H.radius (j+1))) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)=(law H P).real {z | z∈mark (label H j z w)}) ∧
      ∀ h : Score b → Bool, Measurable h → variation H P j mark h≤S.raw (fun X Y => disagree (h X) (h Y))

axiom final_level (H : Plan U k) (P : Sampler M k) (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H (U.stages-1)⌉₊:ℝ)+H.radius U.stages≤R) :
    let j := U.stages-1
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)≤cells H j*(15/(8*H.radius U.stages)) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)=1) ∧
      ∀ h : Score b → Bool, Measurable h → variation H P j (fun _ => Set.univ) h≤S.raw (fun X Y => disagree (h X) (h Y))

end
end Lax641446.HistoryVariation
