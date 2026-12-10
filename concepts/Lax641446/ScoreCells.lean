import Lax641446.ScorePathMenu
import Lax641446.ProjectedGradients
import Mathlib.Tactic.DeriveFintype

/-!
---
title: Formal cells of the labelled score experiment
type: construction
---
Refinement records the primary questions of every unfrozen slot, even
when its summand is replaced. It also records both fresh path lists.
A shared slot contributes only zero padding to its fresh lists. All
binary cells are kept, including inconsistent answers and empty cells.
-/
namespace Lax641446.ScoreCells
open Lax641446.ScoreKeys Lax641446.CellSmoothing Lax641446.RoundedScores
open Lax641446.FiniteWeights Lax641446.ExteriorSelection MeasureTheory
noncomputable section

structure Program (b k : ℕ) where
  names : Names b k
  test : Cube k → Bool
  deriving Fintype

def Program.eval {b k : ℕ} (P : Program b k) (w : Assignment b) := P.test (restrictBits P.names w)
def blank (b k : ℕ) : Program b k := ⟨fun _ => none,fun _ => false⟩

structure Record (b k : ℕ) where
  primary : Program b k
  fresh : Option (Program b k × Program b k)

def entry {b k : ℕ} (x : Record b k) : Fin 3 → Program b k :=
  ![x.primary,x.fresh.elim (blank b k) Prod.fst,x.fresh.elim (blank b k) Prod.snd]

def number (k : ℕ) : Cube k ≃ Fin (2^k) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Cube]))
def cell {b k : ℕ} (names : Names b k) (w : Assignment b) := number k (restrictBits names w)
def address {s k : ℕ} (i : Fin s) (t : Fin 3) (q : Fin k) : Fin (s*(3*k)) :=
  finProdFinEquiv (i,finProdFinEquiv (t,q))

def refine {b a k s : ℕ} (old : Names b a) (x : Fin s → Record b k) : Names b (a+s*(3*k)) :=
  Fin.addCases old fun j =>
    let io := finProdFinEquiv.symm j
    let tq := finProdFinEquiv.symm io.2
    (entry (x io.1) tq.1).names tq.2

def parent (a s k : ℕ) (z : Fin (2^(a+s*(3*k)))) : Fin (2^a) :=
  number a (fun i => (number _).symm z (Fin.castAdd _ i))
def answers {a s k : ℕ} (z : Fin (2^(a+s*(3*k)))) (i : Fin s) (t : Fin 3) : Cube k :=
  fun q => (number _).symm z (Fin.natAdd a (address i t q))

axiom refinement {b a k s : ℕ} (old : Names b a) (x : Fin s → Record b k) (w : Assignment b) :
    parent a s k (cell (refine old x) w) = cell old w ∧
    ∀ i t, answers (cell (refine old x) w) i t = restrictBits (entry (x i) t).names w

def samples {b k : ℕ} (x : Record b k) (a t : ℝ) : Lax641446.ScorePathMenu.Data b :=
  (((entry x 1).eval,(entry x 2).eval),a,t)
def cellSamples {b k s l : ℕ} (x : Fin s → Record b k) (i : Fin s) (z : Fin (2^(l+s*(3*k))))
    (a t : ℝ) : Lax641446.ScorePathMenu.Data b :=
  ((fun _ => (entry (x i) 1).test (answers z i 1),fun _ => (entry (x i) 2).test (answers z i 2)),a,t)

axiom slot {b l k s : ℕ} (M : Tests b) (old : Names b l) (x : Fin s → Record b k)
    (i : Fin s) (mode : Lax641446.ScorePathMenu.Mode M) (τ : Fin (2^l) → Bool)
    (a t : ℝ) (w : Assignment b) :
    let z := cell (refine old x) w
    (x i).primary.eval w = (x i).primary.test (answers z i 0) ∧
    Lax641446.ScorePathMenu.endpoints M mode (τ (cell old w)) (samples (x i) a t) w =
      Lax641446.ScorePathMenu.endpoints M mode (τ (parent l s k z)) (cellSamples x i z a t) (fun _ => false) ∧
    Lax641446.ScorePathMenu.path M mode (τ (cell old w)) (samples (x i) a t) w =
      Lax641446.ScorePathMenu.path M mode (τ (parent l s k z)) (cellSamples x i z a t) (fun _ => false)

def liftShift {b k : ℕ} (names : Names b k) (B : Score b) (v : Vec (2^k)) : Score b :=
  fun w => B w+v (cell names w)
def lookup {b k : ℕ} (names : Names b k) (B : Score b) (H : Score b → Bool) (v : Vec (2^k)) :=
  indicator (H (liftShift names B v))
def value {b k : ℕ} (ξ : ℝ) (names : Names b k) (B : Score b) (H : Score b → Bool) :=
  smoothed ξ (lookup names B H) 0
def component {b k : ℕ} (ξ : ℝ) (names : Names b k) (B : Score b) (H : Score b → Bool) :=
  gradient ξ (lookup names B H) 0

axiom derivative {b k : ℕ} (ξ : ℝ) (pos : 0 < ξ) (names : Names b k) (B : Score b) (H : Score b → Bool)
    (mh : Measurable H) (v : Vec (2^k)) (t : ℝ) :
    HasDerivAt (fun r : ℝ => value ξ names (liftShift names B (r • v)) H)
      (∑ z, v z * component ξ names (liftShift names B (t • v)) H z) t

axiom empty {b k : ℕ} (ξ : ℝ) (pos : 0 < ξ) (names : Names b k) (B : Score b) (H : Score b → Bool)
    (mh : Measurable H) (z : Fin (2^k)) (vacant : ∀ w, cell names w ≠ z) :
    component ξ names B H z = 0

end
end Lax641446.ScoreCells
