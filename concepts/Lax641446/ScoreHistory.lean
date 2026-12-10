import Lax641446.PresentedTrials

/-!
---
title: The multistage score experiment and its cumulative witness displacement
type: construction
---
After fixing the frozen slots, sample independent batches of full
labelled trials. Interpret each descriptor using the preceding random
partition and refine that partition with the current question lists.
Future batches retain their primary scores until processed. The total
mean witness displacement through any prefix is bounded by the sum of
the allocated stage displacements.
-/
namespace Lax641446.ScoreHistory
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores
open Lax641446.PrimitivePrograms Lax641446.PresentedTrials Lax641446.ExteriorSelection
open Lax641446.FiniteWeights
noncomputable section
variable {b k : ℕ}

structure Stage where
  count : ℕ
  scale : ℝ
  rate : ℝ
  lower : 0 ≤ rate
  upper : rate ≤ 1

def nextSize (k l : ℕ) (j : Stage) := l+j.count*(3*k)
abbrev Batch (M : Tests b) (k l : ℕ) (j : Stage) := Fin j.count → Sample M k (2^l)
def batchLaw {M : Tests b} (P : Sampler M k) (l : ℕ) (j : Stage) : Measure (Batch M k l j) :=
  Measure.pi (fun _ : Fin j.count => sampleLaw P (2^l) j.rate j.lower j.upper)
def nextNames {M : Tests b} {l : ℕ} (old : Names b l) {j : Stage} (x : Batch M k l j) : Names b (nextSize k l j) :=
  refine old (fun i => questions (x i))
def primary {M : Tests b} {l : ℕ} (j : Stage) (x : Batch M k l j) (w : Assignment b) :=
  j.scale*∑ i, (x i).1.2*indicator ((x i).1.1.eval w)
def actual {M : Tests b} {l : ℕ} (old : Names b l) (j : Stage) (x : Batch M k l j) (w : Assignment b) :=
  j.scale*∑ i, trialScore old (x i) w

def World (M : Tests b) (k : ℕ) : ℕ → List Stage → Type
  | _, [] => Unit
  | l, j::js => Batch M k l j × World M k (nextSize k l j) js

@[reducible] instance worldSpace (M : Tests b) (k : ℕ) : (l : ℕ) → (js : List Stage) → MeasurableSpace (World M k l js)
  | _, [] => inferInstanceAs (MeasurableSpace Unit)
  | l, j::js => @Prod.instMeasurableSpace (Batch M k l j) (World M k (nextSize k l j) js) inferInstance (worldSpace M k _ js)

def worldLaw {M : Tests b} (P : Sampler M k) : (l : ℕ) → (js : List Stage) → Measure (World M k l js)
  | _, [] => Measure.dirac ()
  | l, j::js => (batchLaw P l j).prod (worldLaw P (nextSize k l j) js)

def start {M : Tests b} : (l : ℕ) → (js : List Stage) → World M k l js → Score b
  | _, [], _ => 0
  | l, j::js, x => primary j x.1 + start (nextSize k l j) js x.2

/-- The ordered primary scales of all unfrozen slots. -/
def weights (js : List Stage) := js.flatMap (fun j => List.replicate j.count j.scale)

axiom demand_marginal {M : Tests b} (P : Sampler M k) (l : ℕ) (js : List Stage) :
    MeasurePreserving (start (M := M) (k := k) l js) (worldLaw P l js)
      (Lax641446.PrimaryScoreLaw.demand (Lax641446.WidthThreshold.vertical M none) (weights js))

def after {M : Tests b} : {l : ℕ} → (old : Names b l) → (js : List Stage) → ℕ → World M k l js → Score b
  | _, _, [], _, _ => 0
  | l, _, j::js, 0, x => start l (j::js) x
  | _, old, j::js, t+1, x => actual old j x.1 + after (nextNames old x.1) js t x.2

def endSize (k : ℕ) : ℕ → List Stage → ℕ
  | l, [] => l
  | l, j::js => endSize k (nextSize k l j) js
def ending {M : Tests b} : {l : ℕ} → Names b l → (js : List Stage) → World M k l js → Names b (endSize k l js)
  | _, old, [], _ => old
  | _, old, _::js, x => ending (nextNames old x.1) js x.2
def prefixCell (k : ℕ) : (l : ℕ) → (js : List Stage) → Fin (2^(endSize k l js)) → Fin (2^l)
  | _, [], z => z
  | l, j::js, z => parent l j.count k (prefixCell k (nextSize k l j) js z)
def table {M : Tests b} : (l : ℕ) → (js : List Stage) → ℕ → World M k l js → Fin (2^(endSize k l js)) → ℝ
  | _, [], _, _, _ => 0
  | l, j::js, t, x, z =>
    let u := prefixCell k (nextSize k l j) js z
    let q := fun i => if t = 0 then (x.1 i).1.2 * indicator ((x.1 i).1.1.test (answers u i 0)) else onCell x.1 i u
    j.scale*∑ i, q i + table (nextSize k l j) js (t-1) x.2 z

axiom locality {M : Tests b} {l : ℕ} (old : Names b l) (js : List Stage) (t : ℕ)
    (x : World M k l js) (w : Assignment b) :
    after old js t x w = table l js t x (cell (ending old js x) w) ∧
    endSize k l js = l+(js.map (fun j => j.count*(3*k))).sum

/-- Contribution deleted when removing a chosen set of actual or primary slots. -/
def selected {M : Tests b} {l : ℕ} (old : Names b l) (j : Stage) (actualSlot : Bool) (S : Finset (Fin j.count))
    (x : Batch M k l j) (w : Assignment b) :=
  j.scale*∑ i ∈ S, if actualSlot then trialScore old (x i) w else (x i).1.2*indicator ((x i).1.1.eval w)

axiom deletion {M : Tests b} (P : Sampler M k) (l : ℕ) (j : Stage) :
    ∀ᵐ x ∂batchLaw P l j, ∀ (old : Names b l) w d (S : Finset (Fin j.count)),
      |selected old j d S x w| ≤ S.card*|j.scale|

axiom range {M : Tests b} (P : Sampler M k) (l : ℕ) (js : List Stage) :
    ∀ᵐ x ∂worldLaw P l js, ∀ (old : Names b l) (w : Assignment b) (t : ℕ),
      |after old js t x w| ≤ (js.map (fun j => (j.count:ℝ)*|j.scale|)).sum

def allocation (p : ℝ) (m : ℕ) (j : Stage) := 4*Real.sqrt (j.rate/(p*m))

axiom probability {M : Tests b} (P : Sampler M k) (l : ℕ) (js : List Stage) :
    IsProbabilityMeasure (worldLaw P l js)

axiom displacement {M : Tests b} (P : Sampler M k) (p : ℝ) (m : ℕ) (hp : 0 < p) (hm : 0 < m)
    {l : ℕ} (old : Names b l) (js : List Stage) (fits : ∀ j ∈ js, j.count*j.scale^2*p*m ≤ 4) (t : ℕ) (w : Assignment b) :
    let d := fun x : World M k l js => after old js t x w-start l js x w
    Integrable d (worldLaw P l js) ∧ (∫ x, |d x| ∂worldLaw P l js) ≤ ((js.take t).map (allocation p m)).sum

end
end Lax641446.ScoreHistory
