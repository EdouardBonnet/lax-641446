import Lax641446.ConditionalWorld
import Lax641446Proofs.ConditionalSlot
import Lax641446Proofs.PublicMenu

namespace Lax641446Proofs.ConditionalWorld
open MeasureTheory Lax641446.ScoreHistory Lax641446.PresentedTrials
open Lax641446.ScoreCells Lax641446.ScorePathMenu Lax641446.ProgramBank
open Lax641446.GapReduction Lax641446.UniformMixtures Lax641446.FourCalibration
open Lax641446.PrefixLaws Lax641446.ExteriorSelection Lax641446.ConditionalWorld
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {I : Type} {b : Formula → ℕ} {k : ℕ} (F : Formula) {M : Tests (b F)}
    (V : Menu (Option I) b k) (ix : Mode M → I)

instance one (l : ℕ) (j : Stage) (z : Row V F) :
    IsProbabilityMeasure (single F V ix l j z) := by
  unfold single
  infer_instance

instance probability (l : ℕ) (js : List Stage) (z : Seed V (Places js) F) :
    IsProbabilityMeasure (world F V ix l js z) := by
  induction js generalizing l with
  | nil => rw [world]; infer_instance
  | cons j js ih =>
    have hp : IsProbabilityMeasure (world F V ix (nextSize k l j) js (fun p => z (.inr p))) :=
      ih (nextSize k l j) (fun p => z (.inr p))
    have hq : IsProbabilityMeasure (Measure.pi fun i : Fin j.count => single F V ix l j (z (.inl i))) := by infer_instance
    rw [world]
    exact (show ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y},
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → IsProbabilityMeasure (μ.prod ν) from by
        intro X Y _ _ μ ν h₁ h₂; infer_instance) hq hp

instance pairProb (js : List Stage) (z : Seed V (Places js ⊕ Places js) F) :
    IsProbabilityMeasure (history F V ix js z) := by
  unfold history
  infer_instance

theorem slot [Fintype I] (P : Sampler M k) (h : Correct F V ix P) (l : ℕ) (j : Stage) :
    sampleLaw P (2^l) j.rate j.lower j.upper=mix (single F V ix l j) := by
  have mixSlot := Lax641446.ConditionalSlot.sample P (2^l) j.rate j.lower j.upper (V.n none F)
    (fun i => V.n (some i) F) (V.pos none F) (fun i => V.pos (some i) F) ix
    (fun t => V.draw none F t false)
    (fun i t => (V.draw (some i) F t false,V.draw (some i) F t true)) h.1 h.2
  exact mixSlot.trans (UniformMixtures.reindex
    (Equiv.piOptionEquivProd (β:=fun i => Fin (V.n i F))).symm (single F V ix l j))

theorem batch [Fintype I] (P : Sampler M k) (h : Correct F V ix P) (l : ℕ) (j : Stage) :
    batchLaw P l j = mix (fun z : Seed V (Fin j.count) F =>
      Measure.pi fun i => single F V ix l j (z i)) := by
  unfold batchLaw
  simp only [slot F V ix P h l j]
  exact Lax641446.UniformMixtures.pi (fun _ : Fin j.count => single F V ix l j)

/--
---
conclusion: Lax641446.ConditionalWorld.average
---
Induct on the stages. Each batch uses the product of the single
trial laws. After distributing the averages through this product,
split a program array into the current batch and the remaining
stages. This bijection preserves uniform weights.
-/
theorem average [Fintype I] (P : Sampler M k) (h : Correct F V ix P)
    (l : ℕ) (js : List Stage) : worldLaw P l js = mix (world F V ix l js) := by
  induction js generalizing l with
  | nil =>
    let : Nonempty (Seed V (Places []) F) := ⟨fun _ i => ⟨0,V.pos i F⟩⟩
    rw [worldLaw]
    exact (UniformMixtures.const (I:=Seed V (Places []) F) (Measure.dirac ())).symm
  | cons j js ih =>
    rw [worldLaw,batch F V ix P h,ih,Lax641446.UniformMixtures.prod]
    let e : Seed V (Places (j::js)) F ≃ Seed V (Fin j.count) F × Seed V (Places js) F :=
      Equiv.sumArrowEquivProdArrow (Fin j.count) (Places js) (Row V F)
    exact UniformMixtures.reindex e.symm (world F V ix l (j::js))

/--
---
conclusion: Lax641446.ConditionalWorld.frozen
---
Use the disjoint union of two copies of the stage slots. Its
uniform arrays split into independent arrays for the frozen
and active histories. Both histories keep the original continuous
randomness after the program seeds have been fixed.
-/
theorem frozen [Fintype I] (P : Sampler M k) (h : Correct F V ix P) (js : List Stage) :
    Lax641446.FrozenScoreExperiment.law P 0 js = mix (history F V ix js) := by
  rw [Lax641446.FrozenScoreExperiment.law,Lax641446.ConditionalWorld.average F V ix P h,Lax641446.UniformMixtures.prod]
  exact UniformMixtures.reindex (Equiv.sumArrowEquivProdArrow (Places js) (Places js)
    (Row V F)).symm (history F V ix js)

end
end Lax641446Proofs.ConditionalWorld
