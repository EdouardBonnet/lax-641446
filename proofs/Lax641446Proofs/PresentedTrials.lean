import Lax641446.PresentedTrials
import Lax641446Proofs.PrimitivePrograms
import Lax641446Proofs.ScoreCells
import Lax641446Proofs.PrimaryPresentations
import Lax641446Proofs.ScoreReplacementCost

namespace Lax641446Proofs.PresentedTrials
open MeasureTheory Set Lax641446.ScoreCells Lax641446.PrimitivePrograms Lax641446.ExteriorSelection
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.PrefixLaws Lax641446.WidthThreshold
open Lax641446.RoundedScores Lax641446.ScoreKeys Lax641446.PresentedTrials
open scoped Classical
noncomputable section
variable {b k : ℕ}

/--
---
conclusion: Lax641446.PresentedTrials.exists_sampler
---
Use the primary conjunction program law and the pair of endpoint
programs for each menu mode. Their uniform arity includes all queried
positions, independently of the number of input bit names.
-/
theorem exists_sampler (M : Tests b) (D : Lax641446.PrimitiveFamily.BitSystem b)
    (same : M.system = Lax641446.PrimitiveFamily.system D) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    Nonempty (Sampler M ((M.context+1)*k)) := by
  obtain ⟨law,paths⟩ := Lax641446Proofs.PrimitivePrograms.menu M D same room fits
  obtain ⟨P,hP⟩ := law none
  choose Q hQ using paths
  exact ⟨⟨P,Q,hP,hQ⟩⟩

private theorem seed_for {Z : Type} [Fintype Z] (P : Law Z) (rat : Lax641446.FiniteSeedLaws.RationalLaw P) :
    ∃ (d : ℕ) (hd : 0<d) (f : Fin d → Z), mapLaw (Lax641446.FourCalibration.uniform (Fin d) ⟨⟨0,hd⟩⟩) f=P := by
  obtain ⟨d,hd,n,total,weights⟩ := Lax641446Proofs.FiniteSeedLaws.multiplicities P rat
  obtain ⟨f,eq⟩ := Lax641446Proofs.FiniteSeedLaws.uniform_seed P d hd n total weights
  exact ⟨d,hd,f,eq⟩

/--
---
conclusion: Lax641446.PresentedTrials.uniform_sampler
---
The primitive construction retains rational weights on the complete
query programs and on the jointly drawn endpoint programs. Enumerating
their exact integer multiplicities realizes the same laws by a uniform
public seed for each mode.
-/
theorem uniform_sampler (M : Tests b) (D : Lax641446.PrimitiveFamily.BitSystem b) (input : Lax641446.FiniteSeedLaws.Input D)
    (same : M.system = Lax641446.PrimitiveFamily.system D) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    ∃ P : Sampler M ((M.context+1)*k), Nonempty (UniformSeeds P) := by
  obtain ⟨yes,no⟩ := Lax641446Proofs.PrimitivePrograms.menu_seeds M D same room fits
  obtain ⟨Q,hQ,qrat⟩ := yes none
  choose R hR rrat using no
  let P : Sampler M ((M.context+1)*k) := ⟨Q,R,hQ,hR⟩
  obtain ⟨d,hd,f,hf⟩ := seed_for Q (qrat input)
  choose ds hp g hg using fun m => seed_for (R m) (rrat m input)
  exact ⟨P,⟨⟨d,hd,f,hf,ds,hp,g,hg⟩⟩⟩

private def readData (z : Fresh b k) : Data b := (pairEval z.1,z.2)

private theorem mappedData {M : Tests b} (P : Sampler M k) (m : Mode M) :
    MeasurePreserving readData (freshLaw P m) (dataLaw M m) := by
  have h := Lax641446Proofs.PrimaryPresentations.pmf_map (P.fresh m) pairEval
  rw [P.fresh_law] at h
  exact h.prod (MeasurePreserving.id _)

private theorem mappedTrial {M : Tests b} (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    MeasurePreserving (fun z : Option (Tag M J) × Fresh b k => (z.1,readData z.2)) (trialLaw P J α h0 h1) (trial M J α h0 h1) := by
  have mf : Measurable (readData (b := b) (k := k)) :=
    ((measurable_of_finite pairEval).comp measurable_fst).prodMk measurable_snd
  let f (z : Option (Tag M J) × Fresh b k) := (z.1,readData z.2)
  have m : Measurable f := measurable_fst.prodMk (mf.comp measurable_snd)
  refine ⟨m,?_⟩
  ext s ms
  rw [Measure.map_apply m ms,trialLaw,trial,Measure.finsetSum_apply,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro c _
  have put (c : Option (Tag M J)) : Measurable (fun z : Fresh b k => (c,z)) := measurable_const.prodMk measurable_id
  have put' (c : Option (Tag M J)) : Measurable (fun z : Data b => (c,z)) := measurable_const.prodMk measurable_id
  rw [Measure.smul_apply,Measure.smul_apply,Measure.map_apply (put c) (m ms),Measure.map_apply (put' c) ms]
  congr 1
  have law : MeasurePreserving readData (freshLaw P (chosen c)) (payload M J c) := by
    cases c <;> exact mappedData P _
  rw [←law.map_eq,Measure.map_apply mf (put' c ms)]
  rfl

/--
---
conclusion: Lax641446.PresentedTrials.distribution
---
Reading a fresh program pair pushes its finite law to the given joint
predicate law. Keep its amplitude, time and tag fixed under the map.
Sum the pushforwards over tags and take the independent product with
the primary program and amplitude.
-/
theorem distribution {M : Tests b} (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsProbabilityMeasure (sampleLaw P J α h0 h1) ∧
    MeasurePreserving decode (sampleLaw P J α h0 h1) (Lax641446.ScoreReplacementCost.law M (vertical M none) J α h0 h1) := by
  have path := mappedTrial P J α h0 h1
  have q := (Lax641446Proofs.ScorePathMenu.distribution M J α h0 h1).1
  let f := fun z : Option (Tag M J) × Fresh b k => (z.1,readData z.2)
  have mapped : IsProbabilityMeasure ((trialLaw P J α h0 h1).map f) := by simpa only [f,path.map_eq] using q
  have p := Measure.isProbabilityMeasure_of_map (μ := trialLaw P J α h0 h1) f
  have h := Lax641446Proofs.PrimaryPresentations.pmf_map P.primary Program.eval
  rw [P.primary_law] at h
  refine ⟨?_,(h.prod (MeasurePreserving.id amplitude)).prod path⟩
  unfold sampleLaw
  infer_instance

/--
---
conclusion: Lax641446.PresentedTrials.cells
---
On a shared trial the primary program evaluates on its first block of
answers. On replacement the two fresh query blocks determine both
endpoints, and the parent prefix determines the descriptor. Multiplying
the interpolated value by the stored sign recovers the slot score.
-/
theorem cells {M : Tests b} {l n : ℕ} (old : Names b l) (x : Fin n → Sample M k (2^l)) (i : Fin n) (w : Assignment b) :
    trialScore old (x i) w = onCell x i (cell (refine old (fun j => questions (x j))) w) := by
  let R := fun j => questions (x j)
  let z := cell (refine old R) w
  have hp := (Lax641446Proofs.ScoreCells.refinement old R w).2 i 0
  cases eq : (x i).2.1 with
  | none =>
    simp only [trialScore,decode,Lax641446.ScorePathMenu.update,eq,onCell]
    change _ = (x i).1.2 * Lax641446.FiniteWeights.indicator ((x i).1.1.test (answers z i 0))
    rw [hp]
    rfl
  | some c =>
    have h := (Lax641446Proofs.ScoreCells.slot M old R i c.1 c.2.1 (x i).2.2.2.1 (x i).2.2.2.2 w).2.2
    have data : samples (R i) (x i).2.2.2.1 (x i).2.2.2.2 = readData (x i).2.2 := by
      simp [samples,R,questions,eq,entry,readData,pairEval]
    rw [data] at h
    simpa only [trialScore,decode,eq,Lax641446.ScorePathMenu.update,onCell,readData,R] using congrArg (fun d => sign c.2.2*d) h

end
end Lax641446Proofs.PresentedTrials
