import Lax641446.UniformComparison
import Lax641446.FreshWriters

/-!
---
title: Independent public program draws for fixed-size comparison experiments
type: construction
---
One copy contains a joint draw for every menu choice. Draw a fixed
number of copies. The name list includes both endpoints and retains
repetitions. The finite pattern of predicates and name equalities
specifies the input to the numerical part of the experiment.
-/
namespace Lax641446.ProgramBank
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.DemandWriters Lax641446.UniformComparison Lax641446.ProgramPatterns
noncomputable section
open scoped Classical

structure Menu (I : Type) (b : Formula → ℕ) (k : ℕ) where
  n : I → Formula → ℕ
  pos : ∀ i F, 0<n i F
  draw : ∀ i F, Fin (n i F) → Bool → Program (b F) k
  reader : I → Bool → Draws k
  read : ∀ i side F, Lax641446.DemandWriters.Reads (reader i side) (encodeFormula F)
    (fun t => draw i F t side)

variable {I : Type} {b : Formula → ℕ} {k a : ℕ}

abbrev Slots (J I : Type) := J × I × Bool
abbrev Seed (V : Menu I b k) (J : Type) (F : Formula) := J → ∀ i, Fin (V.n i F)

def programs (V : Menu I b k) (J : Type) (F : Formula) (z : Seed V J F) (p : Slots J I) :=
  V.draw p.2.1 F (z p.1 p.2.1) p.2.2

def names {L : Type} [Fintype L] {d : ℕ} (v : L → Program d k)
    (_fit : Fintype.card (L × Fin k)≤a) : Names d a :=
  fun i => if h : i.val<Fintype.card (L × Fin k) then
    let r := (Fintype.equivFin (L × Fin k)).symm ⟨i.val,h⟩
    (v r.1).names r.2
  else none

def experiment [Fintype I] (V : Menu I b k) (J : Type) [Fintype J]
    (fit : Fintype.card (Slots J I × Fin k)≤a)
    (C : Lax641446.FiniteIndex.Code (Seed V J)) :
    Indexed (Seed V J) b (Pattern (Slots J I) k) a where
  index := C
  pos F := Nat.zero_lt_of_lt (C.num F (fun _ i => ⟨0,V.pos i F⟩)).isLt
  key F z := pattern (programs V J F z)
  names F z _ := names (programs V J F z) fit

axiom build [Fintype I] (V : Menu I b k) (J : Type) [Fintype J]
    (fit : Fintype.card (Slots J I × Fin k)≤a) :
    ∃ C, Read (experiment V J fit C)

axiom rows {L : Type} [Fintype L] {d : ℕ} (v : L → Program d k)
    (fit : Fintype.card (L × Fin k)≤a) (w : Cube d) (p : L) (i : Fin k) :
    restrictBits (names v fit) w ((Fintype.equivFin _ (p,i)).castLE fit) =
      restrictBits (v p).names w i

end
end Lax641446.ProgramBank
