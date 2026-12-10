import Lax641446.ScoreCells
import Lax641446.FiniteSeedLaws

/-!
---
title: Bounded query programs for the primitive predicate and comparison laws
type: construction
---
Each public seed has a padded list of bit positions and a Boolean function
of its answers. This includes ordinary tests with a rejected public target,
both signs of each parity event, and the induced endpoint and anchor laws.
Sampling programs recovers the entire predicate law and joint endpoint law.
-/
namespace Lax641446.PrimitivePrograms
open Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.ExteriorSelection
open Lax641446.PrefixLaws Lax641446.PrimitiveFamily
open scoped Classical
noncomputable section

def bounded {A E : Type} [Fintype A] [Fintype E] (read : E → A) (P : Law A) :=
  ∃ Q : Law E, mapLaw Q read = P

/-- The same public program law has rational weights whenever the supplied input seed laws do. -/
def sampledFrom {A E : Type} [Fintype A] [Fintype E] (req : Prop) (read : E → A) (P : Law A) :=
  ∃ Q : Law E, mapLaw Q read=P ∧ (req → Lax641446.FiniteSeedLaws.RationalLaw Q)

def constP (b k : ℕ) (c : Bool) : Program b k := ⟨fun _ => none, fun _ => c⟩
def pad {b k n : ℕ} (P : Program b k) (le : k ≤ n) : Program b n :=
  ⟨fun j => if h : j.val < k then P.names ⟨j.val,h⟩ else none,
   fun a => P.test (fun i => a (Fin.castLE le i))⟩
def together {b k n : ℕ} (P : Fin n → Program b k) (f : Cube n → Bool) : Program b (n*k) :=
  ⟨fun j => (P (finProdFinEquiv.symm j).1).names (finProdFinEquiv.symm j).2,
   fun a => f (fun i => (P i).test (fun q => a (finProdFinEquiv (i,q))))⟩

axiom operations {b k n : ℕ} (P : Program b k) (le : k ≤ n) (w : Assignment b) :
    (pad P le).eval w = P.eval w

axiom combine {b k n : ℕ} (P : Fin n → Program b k) (f : Cube n → Bool) (w : Assignment b) :
    (together P f).eval w = f (fun i => (P i).eval w)

def literal {b : ℕ} (i : Fin b) (a : Bool) : Program b 2 :=
  ⟨![some i,none], fun v => decide (v 0=a)⟩
def pairLiteral {b : ℕ} (i j : Fin b) (a : Bool) : Program b 2 :=
  ⟨![some i,some j], fun v => decide ((v 0 ^^ v 1)=a)⟩
def ordinary {b : ℕ} (T : Lax641446.OrdinaryDecoding.Test b) (e : Fin T.seeds) (a : Cube T.arity) :
    Program b T.arity :=
  ⟨fun j => some (T.query e j),fun v => T.passes e a && decide (a=v)⟩

def pairEval {b k : ℕ} (x : Program b k × Program b k) := (x.1.eval,x.2.eval)

axiom primitive_seeds {b k : ℕ} (D : BitSystem b) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    (∀ i, sampledFrom (Lax641446.FiniteSeedLaws.Input D) (Program.eval (b := b) (k := k)) ((system D).law i)) ∧
    (∀ j, sampledFrom (Lax641446.FiniteSeedLaws.Input D) (pairEval (b := b) (k := k)) ((system D).pair j))

axiom menu_seeds {b k : ℕ} (M : Tests b) (D : BitSystem b) (same : M.system = system D)
    (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    let t := M.context+1
    (∀ v, sampledFrom (Lax641446.FiniteSeedLaws.Input D) (Program.eval (b := b) (k := t*k)) (Lax641446.WidthThreshold.vertical M v)) ∧
    (∀ m, sampledFrom (Lax641446.FiniteSeedLaws.Input D) (pairEval (b := b) (k := t*k)) (Lax641446.ScorePathMenu.draw M m))

axiom primitive {b k : ℕ} (D : BitSystem b) (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    (∀ i, bounded (Program.eval (b := b) (k := k)) ((system D).law i)) ∧
    (∀ j, bounded (pairEval (b := b) (k := k)) ((system D).pair j))

axiom menu {b k : ℕ} (M : Tests b) (D : BitSystem b) (same : M.system = system D)
    (room : 8 ≤ k) (fits : ∀ j, (D.test j).arity ≤ k) :
    let t := M.context+1
    (∀ v, bounded (Program.eval (b := b) (k := t*k)) (Lax641446.WidthThreshold.vertical M v)) ∧
    (∀ m, bounded (pairEval (b := b) (k := t*k)) (Lax641446.ScorePathMenu.draw M m))

end
end Lax641446.PrimitivePrograms
