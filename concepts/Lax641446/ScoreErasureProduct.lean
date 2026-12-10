import Lax641446.ScoreErasure

/-!
---
title: Erasure contraction on the full primary score experiment
type: lemma
---
For a fixed tuple of primary predicates, average over their independent
amplitudes. Mixing over tuples recovers the demand measure. Revealing
all predicates retains at most half the variance of any bounded
measurable score lookup, for any background and any list of scales.
-/

namespace Lax641446.ScoreErasureProduct
open MeasureTheory Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.PrimaryScoreLaw
open Lax641446.FiniteWeights Lax641446.EntropyRounding Lax641446.PrefixLaws
noncomputable section

def shift {b : ℕ} (B : Score b) (s : ℝ) (r : Predicate b) (a : ℝ) : Score b :=
  fun w => B w+s*a*indicator (r w)

def conditioned {b : ℕ} : (ss : List ℝ) → (Fin ss.length → Predicate b) → (Score b → ℝ) → Score b → ℝ
  | [], _, F, B => F B
  | s :: ss, r, F, B => ∫ a, conditioned ss (fun i => r i.succ) F (shift B s (r 0) a) ∂amplitude

def prior {b : ℕ} (P : Law (Predicate b)) (n : ℕ) := sampled (fun _ : Fin n => P)

def mixed {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ) (B : Score b) :=
  mean (prior P ss.length) (fun r => conditioned ss r F B)

def spread {α : Type} [Fintype α] (P : Law α) (f : α → ℝ) := mean P (fun r => (f r)^2) - (mean P f)^2

axiom law {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ)
    (mf : Measurable F) (C : ℝ) (bounded : ∀ B, |F B| ≤ C) (B : Score b) :
    mixed P ss F B = ∫ Y, F (B+Y) ∂demand P ss

axiom contraction {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ)
    (mf : Measurable F) (C : ℝ) (bounded : ∀ B, |F B| ≤ C) (B : Score b) :
    2*spread (prior P ss.length) (fun r => conditioned ss r F B) ≤
      (∫ Y, (F (B+Y))^2 ∂demand P ss) - (∫ Y, F (B+Y) ∂demand P ss)^2

axiom binary {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (h : Score b → Bool) (mh : Measurable h) :
    let F := fun y => indicator (h y)
    let m := ∫ y, F y ∂demand P ss
    let ν := m*(1-m)
    ν/2 ≤ ν-spread (prior P ss.length) (fun r => conditioned ss r F 0)

end
end Lax641446.ScoreErasureProduct
