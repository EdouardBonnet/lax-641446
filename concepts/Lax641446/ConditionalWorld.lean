import Lax641446.ConditionalSlot
import Lax641446.PublicMenu

/-!
---
title: Averaging complete comparison histories over public program arrays
type: construction
---
Reserve one independent menu draw for every slot in every stage.
The conditional experiment still samples the original descriptors,
signs, amplitudes and times. The frozen and live parts of the
history use disjoint copies of the program array.
-/
namespace Lax641446.ConditionalWorld
open MeasureTheory Lax641446.ScoreHistory Lax641446.PresentedTrials
open Lax641446.ScoreCells Lax641446.ScorePathMenu Lax641446.ProgramBank
open Lax641446.GapReduction Lax641446.UniformMixtures Lax641446.FourCalibration
open Lax641446.PrefixLaws Lax641446.ExteriorSelection
open scoped Classical
noncomputable section

def Places : List Stage → Type
  | [] => Empty
  | j::js => Fin j.count ⊕ Places js

instance placesFinite : (js : List Stage) → Fintype (Places js)
  | [] => inferInstanceAs (Fintype Empty)
  | j::js =>
    let : Fintype (Places js) := placesFinite js
    inferInstanceAs (Fintype (Fin j.count ⊕ Places js))

variable {I : Type} {b : Formula → ℕ} {k : ℕ} (F : Formula) {M : Tests (b F)}
    (V : Menu (Option I) b k) (ix : Mode M → I)

abbrev Row (V : Menu (Option I) b k) (F : Formula) := ∀ i, Fin (V.n i F)

def single (l : ℕ) (j : Stage) (z : Row V F) : Measure (Sample M k (2^l)) :=
  Lax641446.ConditionalSlot.conditional _ j.rate j.lower j.upper (V.draw none F (z none) false)
    (fun m => let i := some (ix m)
              (V.draw i F (z i) false,V.draw i F (z i) true))

def world : (l : ℕ) → (js : List Stage) → Seed V (Places js) F → Measure (World M k l js)
  | _,[],_ => Measure.dirac ()
  | l,j::js,z =>
    (Measure.pi (fun i : Fin j.count => single F V ix l j (z (.inl i)))).prod
      (world (nextSize k l j) js (fun p => z (.inr p)))

def Correct (P : Sampler M k) :=
  mapLaw (uniform _ ⟨⟨0,V.pos none F⟩⟩) (fun i => V.draw none F i false) = P.primary ∧
  ∀ m : Mode M, let j := some (ix m)
    mapLaw (uniform _ ⟨⟨0,V.pos j F⟩⟩) (fun i => (V.draw j F i false,V.draw j F i true)) = P.fresh m

axiom average [Fintype I] (P : Sampler M k) (h : Correct F V ix P)
    (l : ℕ) (js : List Stage) : worldLaw P l js = mix (world F V ix l js)

def history (js : List Stage) (z : Seed V (Places js ⊕ Places js) F) :=
  (world F V ix 0 js (fun p => z (.inl p))).prod (world F V ix 0 js (fun p => z (.inr p)))

axiom frozen [Fintype I] (P : Sampler M k) (h : Correct F V ix P) (js : List Stage) :
    Lax641446.FrozenScoreExperiment.law P 0 js = mix (history F V ix js)

end
end Lax641446.ConditionalWorld
