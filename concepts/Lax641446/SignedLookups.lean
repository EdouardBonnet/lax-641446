import Lax641446.SignedBackground
import Lax641446.ExteriorIntegration

/-!
---
title: Common smoothed endpoint lookups on actual predicates
type: construction
---
At a fixed history and slot, first integrate the preceding smoothing
noise. Every mode then reads from the same family of lower, upper and
ordinary amplitude lookups. The exterior average of an ordinary
amplitude lookup is precisely the one used to define the coarse signal.
-/
namespace Lax641446.SignedLookups
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.ScorePathMenu Lax641446.AdaptiveSlot Lax641446.ForcedPathLaw
open Lax641446.HistoryNoise Lax641446.FiniteWeights Lax641446.PrimaryHistories Lax641446.SignedBackground
noncomputable section
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}
instance : MeasurableSpace (Option Bool) := ⊤
instance : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ => trivial⟩

abbrev Setting (b : ℕ) := (Option Bool × Predicate b) × ℝ
def high (r : Predicate b) : Setting b := ((some true,r),0)
def low (r : Predicate b) : Setting b := ((some false,r),0)
def atAmp (r : Predicate b) (a : ℝ) : Setting b := ((none,r),a)

def factor (o : Option Bool) (a : ℝ) (d : Bool) : ℝ :=
  match o with
  | none => a
  | some true => sign d
  | some false => -sign d

def read (s : ℝ) (h : Score b → Bool) (e : Setting b) (v : State b) := indicator (h (fun w =>
  v.1 w+s*factor e.1.1 e.2 (v.2 w)*indicator (e.1.2 w)))

def choose (m : Mode M) (side : Bool) (x : Data b) : Setting b :=
  match m with
  | .inl _ => if side then high x.1.1 else low x.1.1
  | .inr (.inl (_,true)) => high (if side then x.1.2 else x.1.1)
  | .inr (.inl (_,false)) => low (if side then x.1.1 else x.1.2)
  | .inr (.inr true) => if side then atAmp x.1.1 x.2.1 else low x.1.1
  | .inr (.inr false) => if side then high x.1.1 else atAmp x.1.1 x.2.1

def smoothed (D : Test H M) (σ : History H M → Descriptor D) (h : Score b → Bool) (e : Setting b) (z : History H M × Fin D.count) :=
  ∫ r, read D.stage.scale h e (state D σ z.2 z.1 r) ∂noiseLaw k 0 H.history H.radius

def width (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (h : Score b → Bool) (x : Labels b k H.history) (r : Predicate b) :=
  (∫ y, smoothed D σ h (high r) y-smoothed D σ h (low r) y ∂(Lax641446.ExteriorHistories.law H P x).prod D.indexLaw)/D.stage.scale

axiom measurable (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ) (h : Score b → Bool) (mh : Measurable h) :
    Measurable (Function.uncurry (smoothed D σ h)) ∧ (∀ e z, 0≤smoothed D σ h e z ∧ smoothed D σ h e z≤1) ∧
      Measurable (Function.uncurry (width D P σ h))

axiom endpoint (D : Test H M) (m : Mode M) (σ : History H M → Descriptor D) (h : Score b → Bool)
    (x : Lax641446.ForcedPathLaw.Sample D) (side : Bool) :
    Lax641446.ForcedDecrease.lookup D m σ h D.pre.length x (if side then 1 else 0)=
      smoothed D σ h (choose m side (Lax641446.PrimitivePrograms.pairEval x.2.1,x.2.2)) x.1

axiom amplitude (D : Test H M) (P : Sampler M k) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (x : Labels b k H.history) (r : Predicate b) (a : ℝ) :
    (∫ y, smoothed D σ h (atAmp r a) y ∂(Lax641446.ExteriorHistories.law H P x).prod D.indexLaw)=
      Lax641446.SharedLookupKernel.value D P h x r a
end
end Lax641446.SignedLookups
