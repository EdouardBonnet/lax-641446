import Lax641446.TowerPackedColumns

/-!
---
title: Finite ground-field equations defining the global pencil space
type: construction
---
The procedure tests the exceptional points and infinity. For each
point it builds one block for each monomial coordinate of the chosen
power. Every entry is computed over the finite field. The simultaneous
kernel consists exactly of the ground sections with the required
global pole bounds.
-/
namespace Lax641446.TowerGroundMatrix
open Lax641446.TowerField Lax641446.TowerCompanion Lax641446.TowerPolynomialData
open Lax641446.TowerPackedColumns Lax641446.TowerPowerTest Lax641446.TowerGlobalSpace
open Lax641446.TowerMonomialBounds Lax641446.TowerNegativeRows
open Lax641446.TowerJets
variable {F K : Type} [Field F] [Field K] [Algebra F K] {r n w : ℕ}

def allowance (r n : ℕ) := (r^n-1)*exponent r n
def limit (r n : ℕ) := r^n*(allowance r n+exponent r n)
def steps (r n q : ℕ) := powerIndex q (limit r n)
def pole (r : ℕ) (u : Option F) := u.elim (r+1) (fun _ => 0)

def columns (pos : 0<r) (q H w : ℕ) (u : Option F) (j : Index r n)
    (a : Fin (r^n*w)) : Fraction F :=
  let z := decode r n w a
  Lax641446.TowerPowerColumns.column pos q (steps r n q) H z.2.val u j z.1

def block [DecidableEq F] (pos : 0<r) (q H d : ℕ) (u : Option F) (x : Fin (r^n*w) → F) :=
  let h := allowance r n + d*q^(steps r n q)
  ∀ j : Index r n, ∀ i : Fin (count (columns pos q H w u j) h),
    ∑ a, x a*entry (columns pos q H w u j) i a=0

def width (r H : ℕ) := (r+1)*H+1

def constraints [Fintype F] [DecidableEq F] (pos : 0<r) (n H : ℕ) (x : Fin (r^n*width r H) → F) :=
  ∀ u : Option F, (∀ a, u=some a → a^r=a) →
    block (n:=n) (w:=width r H) pos (Fintype.card F) H (pole r u) u x

def test [Fintype F] [DecidableEq F] (pos : 0<r) (n H : ℕ) (x : Fin (r^n*width r H) → F) : Bool :=
  @decide (constraints pos n H x) (by unfold constraints block; dsimp only; infer_instance)

axiom local_test [Fintype F] [DecidableEq F] [CharP K 2] [IsAlgClosed K]
    (s : ℕ) (positive : 0<s) (n H : ℕ) (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (u : Option F) (bad : ∀ a, u=some a → a^(2^s)=a) (d : ℕ) (x : Fin ((2^s)^n*w) → F) :
    block (n:=n) (w:=w) (by positivity : 0<2^s) (Fintype.card F) H d u x ↔
      regularAt L (u.map (algebraMap F K)) d (sectionAt L H x)

axiom global_test [Fintype F] [DecidableEq F] [CharP K 2] [IsAlgClosed K]
    (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n H : ℕ) (L : Level K (2^s) n) (liftable : AllowsEvaluation L)
    (x : Fin ((2^s)^n*width (2^s) H) → F) :
    test (by positivity : 0<2^s) n H x=true ↔ allowed L (2^s+1) (sectionAt L H x)

end Lax641446.TowerGroundMatrix
