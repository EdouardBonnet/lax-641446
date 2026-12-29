import Lax641446.DemandWriters
import Lax641446.PrimitivePrograms
import Lax641446.ScoreTestParameters

/-!
---
title: Uniform sampling of mixed conjunctions
type: construction
---
A fixed number of primitive laws may have different seed counts.
Choose a type uniformly and give every type its own independent seed.
Read the program for the chosen type. Repeat this experiment independently
and concatenate its query lists to obtain the primary conjunction.
-/
namespace Lax641446.PrimaryWriters
open Lax641446.GapReduction Lax641446.ScoreCells Lax641446.PrimitivePrograms
open Lax641446.DemandWriters Lax641446.PrefixLaws Lax641446.ExteriorSelection Lax641446.DemandTemplate
open Lax641446.FourCalibration
noncomputable section

variable {t k b d : ℕ} {sizes : Fin t → ℕ}

def pick (draw : ∀ i, Fin (sizes i) → Program b k) (s : Fin (t * ∏ i, sizes i)) :=
  let i := finProdFinEquiv.symm s
  draw i.1 (finPiFinEquiv.symm i.2 i.1)

def repeatDraw (n : ℕ) (draw : Fin d → Program b k) (s : Fin (d^n)) :=
  together (fun i => draw (finFunctionFinEquiv.symm s i)) (fun v => decide (∀ i, v i = true))

axiom mixed (ht : 0<t) (D : Fin t → Draws k) :
    ∃ M : Draws k, ∀ {b : ℕ} {sizes : Fin t → ℕ} (draw : ∀ i, Fin (sizes i) → Program b k) (x : BitString),
      (∀ i, Reads (D i) x (draw i)) → Reads M x (pick draw)

axiom mixture_law (S : Primitive b) (ht : 0<S.types)
    (uniformTypes : S.mix = uniform (Fin S.types) ⟨⟨0,ht⟩⟩)
    {sizes : Fin S.types → ℕ} (hd : ∀ i, 0<sizes i)
    (draw : ∀ i, Fin (sizes i) → Program b k) (laws : ∀ i, predicateLaw (hd i) (draw i) = S.law i) :
    predicateLaw (Nat.mul_pos ht (Finset.prod_pos fun i _ => hd i)) (pick draw) = mixture S

axiom repeated (D : Draws k) (n : ℕ) :
    ∃ P : Draws (n*k), ∀ {b d : ℕ} (draw : Fin d → Program b k) (x : BitString),
      Reads D x draw → Reads P x (repeatDraw n draw)

axiom repeated_law (n : ℕ) (hd : 0<d) (draw : Fin d → Program b k) :
    predicateLaw (pow_pos hd n) (repeatDraw n draw) = productLaw (predicateLaw hd draw) n

open Lax641446.ScoreTestParameters
def Covers (D : Fin t → Draws k) (S : Primitive b) (x : BitString) :=
  ∃ (e : S.types=t) (sizes : Fin S.types → ℕ) (hd : ∀ i, 0<sizes i)
    (draw : ∀ i, Fin (sizes i) → Program b k),
    ∀ i, Reads (D (Fin.cast e i)) x (draw i) ∧ predicateLaw (hd i) (draw i) = S.law i

axiom primary {C : Common} {mix lo up bd : ℝ} (ht : 0<t) (D : Fin t → Draws k)
    (len : C.queries=C.length*k) (E : ∀ F, Presentation C mix lo up bd F)
    (reads : ∀ F, Covers D (E F).M.system (encodeFormula F)) :
    ∃ (P : Draws C.queries) (E' : ∀ F, Presentation C mix lo up bd F),
      ∀ F, Reads P (encodeFormula F) (E' F).publicSeeds.primary ∧
        (E' F).bits=(E F).bits ∧ (E' F).publicSeeds.count =
          (t * ∏ i, (D i).count (encodeFormula F))^C.length

end
end Lax641446.PrimaryWriters
