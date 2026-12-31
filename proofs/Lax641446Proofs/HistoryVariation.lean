import Lax641446.HistoryPrices
import Lax641446Proofs.ScoreIntegrals
import Lax641446.HistoryVariation
import Lax641446Proofs.CellComparisons
import Lax641446Proofs.CumulativeComparison

namespace Lax641446Proofs.HistoryVariation
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreKeys
open Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PresentedTrials
open Lax641446.CumulativeComparison Lax641446.ComparisonTemplates Lax641446.FiniteWeights Lax641446.HistoryVariation
open scoped Classical
noncomputable section
local instance namesSpace (b a : ℕ) : MeasurableSpace (Names b a) := ⊤
local instance namesDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Names b a) := ⟨fun _ => trivial⟩

/--
---
conclusion: Lax641446.HistoryVariation.ancestor
---
The requested level is either the current list or a level in the
remaining history. In the first case the terminal prefix identity
recovers the current cell. In the second, proceed from the refined list.
-/
theorem ancestor {b k l : ℕ} {M : Tests b} (old : Names b l) (js : List Stage) (t : ℕ) (x : World M k l js) (w : Assignment b) :
    project k l js t (cell (ending old js x) w)=cell (levelNames old js t x) w := by
  induction js generalizing l t with
  | nil => cases t <;> rfl
  | cons s js ih =>
    cases t with
    | zero => exact Lax641446Proofs.ScoreHistory.ancestor old (s::js) x w
    | succ t => exact ih (nextNames old x.1) t x.2

variable {b k : ℕ} {M : Tests b} {U : Parameters}

private theorem observed (H : Plan U k) (j : ℕ) (w : Assignment b) (x : WorldPair M k H.history) :
    label H j x w = index H j (project k 0 H.history (j+1) (cell (ending Fin.elim0 H.history x.1.2) w)) :=
  congrArg (index H j) (Lax641446.HistoryVariation.ancestor Fin.elim0 H.history _ x.1.2 w).symm

theorem cell_m (H : Plan U k) (j : ℕ) (w : Assignment b) : Measurable (fun x : WorldPair M k H.history => label H j x w) := by
  let whole (l : Names b (endSize k 0 H.history)) := index H j (project k 0 H.history (j+1) (cell l w))
  rw [show (fun x : WorldPair M k H.history => label H j x w)=(fun x => whole (ending Fin.elim0 H.history x.1.2)) from funext (observed H j w)]
  exact (measurable_of_finite whole).comp ((Lax641446Proofs.CumulativeComparison.end_m Fin.elim0 H.history).comp (measurable_snd.comp measurable_fst))

theorem stage_raw (H : Plan U k) (P : Sampler M k) (j : ℕ) (mark : Fin (cells H j-1+1) → Set (WorldPair M k H.history))
    (mm : ∀ i, MeasurableSet (mark i)) (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H j⌉₊:ℝ)+H.radius (j+1)≤R) :
    ∃ S : Scheme b a, Lax641446.HistoryPrices.Accounts S
      (Lax641446.HistoryPrices.variationCost H j mark (law H P)) ∧
      S.bounded R ∧ S.raw (fun _ _ => 1)≤cells H j*(15/(8*H.radius (j+1))) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)=(law H P).real {z | z∈mark (label H j z w)}) ∧
      ∀ h : Score b → Bool, Measurable h → variation H P j mark h≤S.raw (fun X Y => disagree (h X) (h Y)) := by
  obtain ⟨pr,sup⟩ := Lax641446Proofs.CumulativeComparison.supported H P j ⌈radius H j⌉₊ (Nat.le_ceil _)
  let names := fun z : WorldPair M k H.history => Lax641446Proofs.CumulativeComparison.names H fit z false
  have mn : Measurable names := (measurable_of_finite (fun l : Lax641446.NamedComparison.Lists b a => l false)).comp
    (Lax641446Proofs.CumulativeComparison.named H fit)
  have uniq (x : WorldPair M k H.history) (w v : Assignment b) (same : restrictBits (names x) w=restrictBits (names x) v) :
      second H.history j x w=second H.history j x v ∧ label H j x w=label H j x v := by
    have rows := Lax641446Proofs.CumulativeComparison.split_rows fit (ending Fin.elim0 H.history x.1.1) (ending Fin.elim0 H.history x.1.2) same
    have hcell := congrArg (Lax641446.ScoreCells.number _) rows.2
    refine ⟨Lax641446Proofs.CumulativeComparison.local_rows H fit j x true w v same,?_⟩
    rw [observed,observed]
    exact congrArg (fun c => index H j (project k 0 H.history (j+1) c)) hcell
  let X : Lax641446.CellComparisons.State b a (cells H j-1) (WorldPair M k H.history) :=
    ⟨law H P,pr,names,mn,second H.history j,Lax641446Proofs.CumulativeComparison.measurable_pair H P j true,
      label H j,cell_m H j,mark,mm,uniq⟩
  have pos := ((Lax641446.FundedHistory.stages H).2.2.2 (j+1)).1
  have bound : ∀ᵐ z ∂X.law, ∀ w, |X.base z w|+H.radius (j+1)≤R :=
    sup.mono fun z hz w => (add_le_add (hz true w) le_rfl).trans room
  obtain ⟨S,hs,mass,rep,truth,grad⟩ := Lax641446.CellComparisons.realized X (H.radius (j+1)) pos R bound
  have fixSize : cells H j-1+1=cells H j := by have pos : 0<cells H j := Nat.pow_pos (by decide); omega
  have integral : Lax641446.HistoryPrices.Accounts S
      (Lax641446.HistoryPrices.variationCost H j mark (law H P)) := by
    intro g mg
    apply rep g mg.1
    intro i
    let Y := CellComparisons.sample X _ pos i
    have hf : IsFiniteMeasure (X.measure (H.radius (j+1)) i) := Y.finite
    exact ScoreIntegrals.integrable _ mg (Y.score_m false) (Y.score_m true)
  refine ⟨S,integral,hs,?_,truth,grad⟩
  simpa only [fixSize] using mass

/--
---
conclusion: Lax641446.HistoryVariation.stage
---
Read both histories' terminal lists. They determine the updated score
and all preceding shifts, while the active list also determines the
label at this level. Apply the numerical variation comparison with
these labels and the scheduled fresh radius.
-/
theorem stage (H : Plan U k) (P : Sampler M k) (j : ℕ) (mark : Fin (cells H j-1+1) → Set (WorldPair M k H.history))
    (mm : ∀ i, MeasurableSet (mark i)) (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H j⌉₊:ℝ)+H.radius (j+1)≤R) :
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)≤cells H j*(15/(8*H.radius (j+1))) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)=(law H P).real {z | z∈mark (label H j z w)}) ∧
      ∀ h : Score b → Bool, Measurable h → variation H P j mark h≤S.raw (fun X Y => disagree (h X) (h Y)) := by
  obtain ⟨V,_,rest⟩ := stage_raw H P j mark mm a R fit room
  exact ⟨V,rest⟩

theorem final_level_raw (H : Plan U k) (P : Sampler M k) (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H (U.stages-1)⌉₊:ℝ)+H.radius U.stages≤R) :
    let j := U.stages-1
    ∃ S : Scheme b a, Lax641446.HistoryPrices.Accounts S
      (Lax641446.HistoryPrices.variationCost H j (fun _ => Set.univ) (law H P)) ∧
      S.bounded R ∧ S.raw (fun _ _ => 1)≤cells H j*(15/(8*H.radius U.stages)) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)=1) ∧
      ∀ h : Score b → Bool, Measurable h → variation H P j (fun _ => Set.univ) h≤S.raw (fun X Y => disagree (h X) (h Y)) := by
  let j := U.stages-1
  have len : j+1=U.stages := by have pos := U.stages_pos; dsimp [j]; omega
  obtain ⟨pr,_⟩ := Lax641446Proofs.CumulativeComparison.supported H P j ⌈radius H j⌉₊ (Nat.le_ceil _)
  obtain ⟨S,rep,hs,mass,truth,grad⟩ := stage_raw H P j (fun _ => Set.univ) (fun _ => MeasurableSet.univ) a R fit (by rw [len]; exact room)
  refine ⟨S,rep,hs,by simpa only [len] using mass,?_,grad⟩
  intro w
  exact (truth w).trans (probReal_univ (μ:=law H P))

/--
---
conclusion: Lax641446.HistoryVariation.final_level
---
Test every cell at the last funded level. Each witness belongs to
exactly one cell, so its cost is the full probability of the history.
The comparison controls the final sum of absolute derivatives.
-/
theorem final_level (H : Plan U k) (P : Sampler M k) (a R : ℕ) (fit : endSize k 0 H.history+endSize k 0 H.history≤a)
    (room : (⌈radius H (U.stages-1)⌉₊:ℝ)+H.radius U.stages≤R) :
    let j := U.stages-1
    ∃ S : Scheme b a, S.bounded R ∧ S.raw (fun _ _ => 1)≤cells H j*(15/(8*H.radius U.stages)) ∧
      (∀ w, S.raw (fun X Y => |X w-Y w|)=1) ∧
      ∀ h : Score b → Bool, Measurable h → variation H P j (fun _ => Set.univ) h≤S.raw (fun X Y => disagree (h X) (h Y)) := by
  obtain ⟨V,_,rest⟩ := final_level_raw H P a R fit room
  exact ⟨V,rest⟩

end
end Lax641446Proofs.HistoryVariation
