import Lax641446.FreshWriters

/-!
---
title: Reading all four masked questions from a line test
type: construction
---
The binary line test already lists every nonzero mask at each
time. Attach a uniform injection of four times and a common
nonzero mask. Select the four entries whose masks have the
appropriate interpolation weights.
-/
namespace Lax641446.LineWriters
open Lax641446.GapReduction Lax641446.DemandWriters Lax641446.QuestionWriters
open Lax641446.MaskedParity Lax641446.TargetWriters Lax641446.FieldQuestions
open Lax641446.FourCalibration Lax641446.PrefixLaws
noncomputable section
open scoped Classical
variable {b : ℕ}

structure Layout where
  slots : ℕ
  count : ℕ
  pos : 0<count
  select : Fin count → Fin 4 → Fin slots

def layout (P : Presentation b) : Layout where
  slots := Fintype.card (Fin (Fintype.card P.K) × P.Kˣ)
  count := Fintype.card (Times P.K × P.Kˣ)
  pos := by let := P.fourTimes; exact Fintype.card_pos
  select j i :=
    let a := (Fintype.equivFin (Times P.K × P.Kˣ)).symm j
    Fintype.equivFin _ (Fintype.equivFin P.K (a.1 i),a.2*weight a.1 i)

def seed (P : Presentation b) (z : Fin (lineTest P).seeds × Fin (layout P).count) : Fin P.four.seeds :=
  let line := (Fintype.equivFin (P.space × P.space)).symm z.1
  let a := (Fintype.equivFin (Times P.K × P.Kˣ)).symm z.2
  Fintype.equivFin P.Seed ((a.1,line.2),(line.1,a.2))

axiom law (P : Presentation b) :
    mapLaw (joint (lineTest P).law (uniform _ ⟨⟨0,(layout P).pos⟩⟩)) (seed P) = P.four.law

axiom project (L : Layout) (D : Draws L.slots) :
    ∃ Q : Draws 4, ∀ {b : ℕ} (P : Presentation b) (ℓ : P.K →+ ZMod 2) (x : BitString),
      layout P=L → Sampled D x (binary P ℓ (lineTest P)) →
      Lax641446.QuestionWriters.Questions Q x P.four.law P.four.query

end
end Lax641446.LineWriters
