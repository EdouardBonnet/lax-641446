import Lax641446.FiniteWeights

/-!
---
title: Rational approximations of finite conditional tables
type: lemma
---
A discrete seed chooses a numerical pattern and maps its local outcomes to global keys. For fixed patterns the finitely many conditional masses can be rounded down or up on one rational grid. Averaging with the seed probabilities bounds the total error, independently of the number of seeds and keys.
-/

namespace Lax641446.RationalTables

open Lax641446.FiniteWeights

structure Experiment (keys : ℕ) where
  seeds : ℕ
  patterns : ℕ
  slots : ℕ
  seed : Fin seeds → ℚ
  seed_nonneg : ∀ s, 0 ≤ seed s
  seed_total : ∑ s, seed s = 1
  pattern : Fin seeds → Fin patterns
  key : Fin seeds → Fin slots → Fin keys
  entry : Fin patterns → Fin slots → ℝ
  entry_nonneg : ∀ t j, 0 ≤ entry t j

def push {A : Type} [Semiring A] {s m k : ℕ} (π : Fin s → A)
    (x : Fin s → Fin m → A) (key : Fin s → Fin m → Fin k) (i : Fin k) : A :=
  ∑ t, π t * ∑ j, if key t j = i then x t j else 0

noncomputable section

variable {keys : ℕ}

def Experiment.law (X : Experiment keys) : Fin keys → ℝ :=
  push (fun s => (X.seed s : ℝ)) (fun s => X.entry (X.pattern s)) X.key

def Experiment.denominator (X : Experiment keys) (precision : ℕ) : ℕ :=
  precision * (X.slots + 1)

def floorEntry (d : ℕ) (x : ℝ) : ℚ := (⌊(d : ℝ) * x⌋₊ : ℚ) / d

def ceilEntry (d : ℕ) (x : ℝ) : ℚ := (⌈(d : ℝ) * x⌉₊ : ℚ) / d

def Experiment.lower (X : Experiment keys) (precision : ℕ) : Fin keys → ℚ :=
  push X.seed (fun s j => floorEntry (X.denominator precision) (X.entry (X.pattern s) j)) X.key

def Experiment.upper (X : Experiment keys) (precision : ℕ) : Fin keys → ℚ :=
  push X.seed (fun s j => ceilEntry (X.denominator precision) (X.entry (X.pattern s) j)) X.key

axiom bounds (X : Experiment keys) (precision : ℕ) (hp : 0 < precision) :
    (∀ i, 0 ≤ X.lower precision i ∧ (X.lower precision i : ℝ) ≤ X.law i ∧
      X.law i ≤ (X.upper precision i : ℝ)) ∧
    total X.law - total (fun i => (X.lower precision i : ℝ)) ≤ 1 / (precision : ℝ) ∧
    total (fun i => (X.upper precision i : ℝ)) - total X.law ≤ 1 / (precision : ℝ)

axiom positive_lower (X : Experiment keys) (precision : ℕ) (hp : 0 < precision)
    (δ : ℚ) (hδ : ∀ s, 0 < X.seed s → δ ≤ X.seed s) (i : Fin keys)
    (hi : 0 < X.lower precision i) :
    δ / X.denominator precision ≤ X.lower precision i

end
end Lax641446.RationalTables
