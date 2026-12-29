import Lax641446.ParityWriters

/-!
---
title: Compiling the full family of primitive comparisons
type: construction
---
Fix the ordinary arities and supply readers for the four questions
and the ordinary tests. This determines a fixed list of polynomial-time
readers for every primitive law and every ordered comparison. The type
and comparison counts are independent of the input formula.
-/
namespace Lax641446.PrimitiveWriters
open Lax641446.GapReduction Lax641446.DemandWriters Lax641446.QuestionWriters
open Lax641446.PrimitiveFamily Lax641446.TargetWriters Lax641446.PrimaryWriters
open Lax641446.ExteriorSelection Lax641446.ScoreTestParameters
noncomputable section
open scoped Classical
variable {n k b o : ℕ} {ar : Fin n → ℕ}

structure Inputs (D : Draws 4) (T : ∀ i, Draws (ar i)) (B : BitSystem b) (x : BitString) : Prop where
  tuple : Questions D x B.four.law B.four.query
  tests : ∃ e : B.count=n, ∀ i, Sampled (T (i.cast e)) x (B.test i)

def Pairs (U : Fin o → Draws k × Draws k) (S : Primitive b) (x : BitString) :=
  ∃ e : S.orders=o, ∀ j, Joint (U (j.cast e)).1 (U (j.cast e)).2 x (S.pair j)

axiom primitive (D : Draws 4) (T : ∀ i, Draws (ar i))
    (room : 8≤k) (pos : ∀ i, 0<ar i) (fit : ∀ i, ar i≤k) :
    ∃ (V : Fin (Fintype.card (Node n ar)) → Draws k)
      (U : Fin (Fintype.card (Arrow n ar)) → Draws k × Draws k),
      ∀ {b : ℕ} (B : BitSystem b) (x : BitString), Inputs D T B x →
        Covers V (system B) x ∧ Pairs U (system B) x

axiom primary {C : Common} {mix lo up bd : ℝ} (D : Draws 4) (T : ∀ i, Draws (ar i))
    (room : 8≤k) (pos : ∀ i, 0<ar i) (fit : ∀ i, ar i≤k) (len : C.queries=C.length*k)
    (E : ∀ F, Presentation C mix lo up bd F) (h : ∀ F, Inputs D T (E F).D (encodeFormula F)) :
    ∃ (P : Draws C.queries) (E' : ∀ F, Presentation C mix lo up bd F),
      ∀ F, Reads P (encodeFormula F) (E' F).publicSeeds.primary ∧
        (E' F).bits=(E F).bits

end
end Lax641446.PrimitiveWriters
