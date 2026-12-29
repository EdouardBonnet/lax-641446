import Lax641446.CommonDraws

/-!
---
title: Matching the labelled random trials of two program arrays
type: theorem
---
Relabel the finite set of modes, preserving vertical and ordered
paths. Use the same descriptor, sign, amplitudes and time. The
resulting samples read equal answers at corresponding assignments.
-/
namespace Lax641446.TrialCoupling
open MeasureTheory Lax641446.ScoreCells Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.ExteriorSelection
open Lax641446.WidthThreshold Lax641446.ScoreKeys Lax641446.ConditionalSlot
open Lax641446.FiniteLaws Lax641446.CommonDraws
noncomputable section
open scoped Classical ENNReal

variable {b d k J : ℕ} {M : Tests b} {N : Tests d}

structure Relabel (M : Tests b) (N : Tests d) where
  vert : Vertical M ≃ Vertical N
  order : Ordered M ≃ Ordered N

def modesMap (r : Relabel M N) : Mode M ≃ Mode N :=
  Equiv.sumCongr r.vert (Equiv.sumCongr (Equiv.prodCongr r.order (Equiv.refl _)) (Equiv.refl _))

def tagMap (r : Relabel M N) (J : ℕ) : Option (Tag M J) ≃ Option (Tag N J) :=
  Equiv.optionCongr (Equiv.prodCongr (modesMap r) (Equiv.refl _))

def Reads (R : Cube b → Cube d → Prop) (x : Program b k) (y : Program d k) :=
  x.test=y.test ∧ ∀ w v, R w v → restrictBits x.names w=restrictBits y.names v

def Payload (R : Cube b → Cube d → Prop) (x : Fresh b k) (y : Fresh d k) :=
  Reads R x.1.1 y.1.1 ∧ Reads R x.1.2 y.1.2 ∧ x.2=y.2

def Linked (r : Relabel M N) (R : Cube b → Cube d → Prop) (x : Sample M k J) (y : Sample N k J) :=
  Reads R x.1.1 y.1.1 ∧ x.1.2=y.1.2 ∧ tagMap r J x.2.1=y.2.1 ∧ Payload R x.2.2 y.2.2

axiom trials (r : Relabel M N) (R : Cube b → Cube d → Prop)
    (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    (x : Program b k) (y : Program d k) (u : Mode M → Program b k × Program b k)
    (v : Mode N → Program d k × Program d k) (h : Reads R x y)
    (pairs : ∀ m, Reads R (u m).1 (v (modesMap r m)).1 ∧ Reads R (u m).2 (v (modesMap r m)).2) :
    Coupled (conditional J α h0 h1 x u) (conditional J α h0 h1 y v) (Linked r R)

end
end Lax641446.TrialCoupling
