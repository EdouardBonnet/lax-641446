import Lax641446.QuestionWriters

/-!
---
title: Readers for literal and parity comparisons
type: construction
---
Use 1 or 2 uniform indices for the literal and triple laws. The two
four-question laws use one sampled tuple or two independent tuples.
Each comparison retains the shared target, including the reversal of
the two endpoints for a complement.
-/
namespace Lax641446.ParityWriters
open Lax641446.GapReduction Lax641446.DemandWriters Lax641446.QuestionWriters
open Lax641446.PrimitiveFamily Lax641446.OrdinaryDecoding Lax641446.FourCalibration
open Lax641446.TripleCalibration Lax641446.SumRectangles Lax641446.TagDichotomy
noncomputable section
open scoped Classical
variable {k : ℕ}

axiom literals (D : Draws 4) (room : 8≤k) (paired : Bool) :
    ∃ P : Draws k, ∀ {b : ℕ} (B : BitSystem b) (x : BitString), D.bits x=b →
      Single P x (typeOf B (.literal paired)).law

axiom tuples (D : Draws 4) (room : 8≤k) (paired sg : Bool) (i : Fin 4) :
    ∃ P Q : Draws k, ∀ {b : ℕ} (B : BitSystem b) (x : BitString), Questions D x B.four.law B.four.query →
      Joint P Q x (orderOf B (.tuple paired sg i)).pair

axiom triples (D : Draws 4) (room : 8≤k) (sg : Bool) (i : Fin 3) :
    ∃ P Q : Draws k, ∀ {b : ℕ} (B : BitSystem b) (x : BitString), D.bits x=b →
      Joint P Q x (orderOf B (.triple sg i)).pair

end
end Lax641446.ParityWriters
