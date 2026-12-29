import Lax641446.TrialCoupling

/-!
---
title: Coupling histories before and after forcing a trial
type: theorem
---
Equal program patterns allow a common assignment relation across
the two histories. Changing one active slot uses the same slot,
descriptor and time endpoint in both histories.
-/
namespace Lax641446.WorldCoupling
open MeasureTheory Lax641446.ScoreCells Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.ExteriorSelection
open Lax641446.WidthThreshold Lax641446.ScoreKeys Lax641446.ConditionalSlot
open Lax641446.FiniteLaws Lax641446.CommonDraws
noncomputable section
open scoped Classical ENNReal
open Lax641446.TrialCoupling Lax641446.GapReduction Lax641446.ProgramBank
open Lax641446.ScoreHistory Lax641446.ConditionalWorld Lax641446.ConditionalHistory
open Lax641446.FundedHistory Lax641446.ScoreFunding Lax641446.AdjacentNoise
open Lax641446.CumulativeComparison Lax641446.ProgramPatterns Lax641446.ForcedHistory

variable {b d k : ℕ} {M : Tests b} {N : Tests d}

def All (r : Relabel M N) (R : Cube b → Cube d → Prop) (k : ℕ) :
    (l : ℕ) → (js : List Stage) → World M k l js → World N k l js → Prop
  | _,[],_,_ => True
  | l,j::js,x,y => (∀ i, Linked r R (x.1 i) (y.1 i)) ∧ All r R k (nextSize k l j) js x.2 y.2

def Both (r : Relabel M N) (R : Cube b → Cube d → Prop) (k : ℕ) (js : List Stage)
    (x : History M k js) (y : History N k js) :=
  All r R k 0 js x.1 y.1 ∧ All r R k 0 js x.2 y.2

def Noisy (r : Relabel M N) (R : Cube b → Cube d → Prop) (k : ℕ) (js : List Stage)
    (x : WorldPair M k js) (y : WorldPair N k js) :=
  Both r R k js x.1 y.1 ∧ x.2=y.2

def request (r : Relabel M N) : Request M ≃ Request N :=
  Equiv.optionCongr (Equiv.prodCongr (modesMap r) (Equiv.refl _))

variable {I : Type} {bits : Formula → ℕ} {F G : Formula} {M : Tests (bits F)} {N : Tests (bits G)}
    {U : Parameters} (H : Plan U k) (V : Menu (Option I) bits k)
    (ix : Mode M → I) (iy : Mode N → I) (r : Relabel M N)
    (z : Seed V (Copies H.history) F) (t : Seed V (Copies H.history) G)

def Lines (R : Cube (bits F) → Cube (bits G) → Prop) (a : Row V F) (b : Row V G) :=
  ∀ i s, Reads R (V.draw i F (a i) s) (V.draw i G (b i) s)

axiom normal (align : ∀ m, ix m=iy (modesMap r m))
    (same : pattern (programs V _ F z)=pattern (programs V _ G t)) :
    Coupled (main F V ix H z) (main G V iy H t)
      (Noisy r (Match (programs V _ F z) (programs V _ G t)) k H.history)

axiom replacement (align : ∀ m, ix m=iy (modesMap r m))
    (same : pattern (programs V _ F z)=pattern (programs V _ G t))
    (P : Sampler M k) (Q : Sampler N k)
    (pre : List Stage) (s : Stage) (post : List Stage) (eq : H.history=pre++s::post)
    {n : ℕ} (pos : 0<n) (slot : Fin n → Fin s.count) (req : Request M) :
    Coupled (forced F V ix H pre s post eq pos slot req z)
      (forced G V iy H pre s post eq pos slot (request r req) t)
      (Both r (Match (programs V _ F z) (programs V _ G t)) k H.history)

end
end Lax641446.WorldCoupling
