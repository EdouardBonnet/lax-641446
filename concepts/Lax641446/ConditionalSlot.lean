import Lax641446.UniformMixtures

/-!
---
title: Conditioning a replacement trial on its complete program draws
type: construction
---
Draw one primary seed and one independent seed for every replacement
mode, before sampling the tag. After conditioning, the amplitudes,
tag and time are the only random inputs. The two fresh programs share
one seed. Averaging restores the precise single-slot measure.
-/
namespace Lax641446.ConditionalSlot
open MeasureTheory Lax641446.ScoreCells Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.ExteriorSelection
open Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.UniformMixtures
noncomputable section
open scoped Classical ENNReal

variable {b k : ℕ} {M : Tests b}

def fixedFresh (u : Program b k × Program b k) : Measure (Fresh b k) :=
  (Measure.dirac u).prod (amplitude.prod time)

def conditional (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    (x : Program b k) (u : Mode M → Program b k × Program b k) : Measure (Sample M k J) :=
  ((Measure.dirac x).prod amplitude).prod
    (∑ c : Option (Tag M J), ENNReal.ofReal ((labels M J α h0 h1).weight c) •
      (fixedFresh (u (chosen c))).map (fun y => (c,y)))

axiom sample (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    {I : Type} [Fintype I] (d : ℕ) (n : I → ℕ) (hd : 0<d) (hn : ∀ i, 0<n i)
    (ix : Mode M → I) (x : Fin d → Program b k)
    (u : ∀ i, Fin (n i) → Program b k × Program b k)
    (primary : mapLaw (uniform _ ⟨⟨0,hd⟩⟩) x=P.primary)
    (fresh : ∀ m, mapLaw (uniform _ ⟨⟨0,hn (ix m)⟩⟩) (u (ix m))=P.fresh m) :
    sampleLaw P J α h0 h1 =
      mix (fun z : Fin d × (∀ i, Fin (n i)) =>
        conditional J α h0 h1 (x z.1) (fun m => u (ix m) (z.2 (ix m))))

end
end Lax641446.ConditionalSlot
