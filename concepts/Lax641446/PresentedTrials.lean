import Lax641446.PrimitivePrograms
import Lax641446.ScoreReplacementCost

/-!
---
title: The replacement experiment on actual query presentations
type: construction
---
Draw programs for the primary predicate and the fresh path endpoints
while retaining their queried positions. Reading their truth functions
recovers the joint law of the semantic trials, including the replacement
tag, descriptor, amplitude and time. On a shared trial only the primary
question list enters the next partition.
-/
namespace Lax641446.PresentedTrials
open MeasureTheory Lax641446.ScoreCells Lax641446.PrimitivePrograms Lax641446.ExteriorSelection
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.PrefixLaws Lax641446.WidthThreshold
open Lax641446.RoundedScores Lax641446.ScoreKeys
noncomputable section
variable {b k : ℕ}
instance (b k : ℕ) : MeasurableSpace (Program b k) := ⊤
instance (b k : ℕ) : DiscreteMeasurableSpace (Program b k) := ⟨fun _ => trivial⟩

structure Sampler (M : Tests b) (k : ℕ) where
  primary : Law (Program b k)
  fresh : Mode M → Law (Program b k × Program b k)
  primary_law : mapLaw primary Program.eval = vertical M none
  fresh_law : ∀ m, mapLaw (fresh m) pairEval = draw M m

/-- One finite uniform public draw realizes each complete program law. -/
structure UniformSeeds {M : Tests b} {k : ℕ} (P : Sampler M k) where
  count : ℕ
  positive : 0<count
  primary : Fin count → Program b k
  primary_eq : mapLaw (Lax641446.FourCalibration.uniform (Fin count) ⟨⟨0,positive⟩⟩) primary=P.primary
  freshCount : Mode M → ℕ
  freshPos : ∀ m, 0<freshCount m
  fresh : ∀ m, Fin (freshCount m) → Program b k × Program b k
  fresh_eq : ∀ m, mapLaw (Lax641446.FourCalibration.uniform (Fin (freshCount m)) ⟨⟨0,freshPos m⟩⟩) (fresh m)=P.fresh m

axiom uniform_sampler (M : Tests b) (D : Lax641446.PrimitiveFamily.BitSystem b) (input : Lax641446.FiniteSeedLaws.Input D)
    (same : M.system = Lax641446.PrimitiveFamily.system D) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    ∃ P : Sampler M ((M.context+1)*k), Nonempty (UniformSeeds P)

axiom exists_sampler (M : Tests b) (D : Lax641446.PrimitiveFamily.BitSystem b)
    (same : M.system = Lax641446.PrimitiveFamily.system D) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    Nonempty (Sampler M ((M.context+1)*k))

abbrev Fresh (b k : ℕ) := (Program b k × Program b k) × ℝ × ℝ
abbrev Sample (M : Tests b) (k J : ℕ) := (Program b k × ℝ) × Option (Tag M J) × Fresh b k

def chosen {M : Tests b} {J : ℕ} (tag : Option (Tag M J)) : Mode M :=
  tag.elim (.inr (.inr false)) Prod.fst
def freshLaw {M : Tests b} (P : Sampler M k) (m : Mode M) : Measure (Fresh b k) :=
  (pmf (P.fresh m)).toMeasure.prod (amplitude.prod time)
def trialLaw {M : Tests b} (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :=
  ∑ c, ENNReal.ofReal ((labels M J α h0 h1).weight c) •
    (freshLaw P (chosen c)).map (fun x => (c,x))
def sampleLaw {M : Tests b} (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Measure (Sample M k J) := ((pmf P.primary).toMeasure.prod amplitude).prod (trialLaw P J α h0 h1)
def decode {M : Tests b} {J : ℕ} (x : Sample M k J) : Lax641446.ScoreReplacementCost.State M J :=
  ((x.1.1.eval,x.1.2),x.2.1,pairEval x.2.2.1,x.2.2.2)
def questions {M : Tests b} {J : ℕ} (x : Sample M k J) : Record b k :=
  ⟨x.1.1,x.2.1.map (fun _ => x.2.2.1)⟩

axiom distribution {M : Tests b} (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsProbabilityMeasure (sampleLaw P J α h0 h1) ∧
    MeasurePreserving decode (sampleLaw P J α h0 h1) (Lax641446.ScoreReplacementCost.law M (vertical M none) J α h0 h1)

def trialScore {M : Tests b} {l : ℕ} (old : Names b l) (x : Sample M k (2^l)) : Score b :=
  let d := decode x
  update M (cell old) (fun w => d.1.2 * Lax641446.FiniteWeights.indicator (d.1.1 w)) d.2

def onCell {M : Tests b} {l n : ℕ} (x : Fin n → Sample M k (2^l)) (i : Fin n) (z : Fin (2^(l+n*(3*k)))) :=
  let R := fun j => questions (x j)
  match (x i).2.1 with
  | none => (x i).1.2 * Lax641446.FiniteWeights.indicator ((x i).1.1.test (answers z i 0))
  | some tag => sign tag.2.2 * path M tag.1 (tag.2.1 (parent l n k z))
      (cellSamples R i z (x i).2.2.2.1 (x i).2.2.2.2) (fun _ => false)

axiom cells {M : Tests b} {l n : ℕ} (old : Names b l) (x : Fin n → Sample M k (2^l)) (i : Fin n) (w : Assignment b) :
    trialScore old (x i) w = onCell x i (cell (refine old (fun j => questions (x j))) w)

end
end Lax641446.PresentedTrials
