import Lax641446.KeyWriters
import Lax641446.SeedTables
import Lax641446.DemandTemplate

/-!
---
title: Computing the rounded demand from public query programs
type: construction
---
One public draw supplies a list of query names and a Boolean table.
The product sampler reads the individual draws as digits of its seed.
The amplitudes only enter through a fixed table of integer masses.
-/
namespace Lax641446.DemandWriters
open Lax641446.ScoreKeys Lax641446.KeyWriters Lax641446.GapReduction Lax641446.ScoreCells
open Lax641446.MatrixEncoding Lax641446.TableWriters Lax641446.SeedTables
noncomputable section
open scoped Classical

structure Draws (k : ℕ) where
  bits : BitString → ℕ
  count : BitString → ℕ
  query : BitString → ℕ → Fin k → ℕ
  test : BitString → ℕ → ℕ
  bits_time : Polytime id unary bits
  count_time : Polytime id unary count
  query_time : ∀ i, Polytime oneIndex unary (fun p => query p.1 p.2 i)
  test_time : Polytime oneIndex unary (fun p => test p.1 p.2)

variable {k b d a R m : ℕ}
def code (t : Cube k → Bool) := (Fintype.equivFin _ t).val

structure Reads (D : Draws k) (x : BitString) (draw : Fin d → Program b k) : Prop where
  bits : D.bits x = b
  count : D.count x = d
  query : ∀ (s : Fin d) i, D.query x s i = name ((draw s).names i)
  test : ∀ s : Fin d, D.test x s = code (draw s).test

def coding (B : Reader a (2*R*m+1)) (hm : 0<m) (b : ℕ) : Coding b (B.size b) :=
  ⟨a,R,m,hm,B.number b⟩

axiom compile (D : Draws k) (ss : List ℝ) (B : Reader a (2*R*m+1)) (hm : 0<m)
    (fit : ss.length*k≤a) :
    ∃ (M : Menu) (S : BitString → Seeds), Programs S ∧
      M.slots = Fintype.card (RowTable a (2*R*m+1)) ∧
      ∀ {b d : ℕ} (hd : 0<d) (draw : Fin d → Program b k) (x : BitString), Reads D x draw →
        Presents (S x) M (Lax641446.DemandTemplate.template (coding B hm b) ss hd draw fit).experiment (10^6) false

end
end Lax641446.DemandWriters
