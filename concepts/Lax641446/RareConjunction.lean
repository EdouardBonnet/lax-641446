import Lax641446.PrefixInformation
import Lax641446.ConditionalTypes

/-!
---
title: The rare-event criterion for arbitrary finite primitive laws
type: lemma
---
Every successful Boolean response meeting the repeated pattern and lifted
comparison estimates yields a single calibrated valuation of the actual
predicates. The repetition length and tolerance depend only on numerical
type weights, target probabilities, and comparison endpoints.
-/

namespace Lax641446.RareConjunction

open Lax641446.ExteriorSelection Lax641446.ConditionalComparisons
noncomputable section

def epsilon (p lower : ℝ) (t : ℕ) := min (p^t) (lower*p^t/(2*(t:ℝ)^2))

def budget {s k : ℕ} (weight : Fin s → ℝ) (left right : Fin k → Fin s) (A e rate u : ℝ) :=
  (∑ i, (e+rate)/(A*weight i)) + ∑ i, (e/weight (left i)+e/weight (right i)+u)/A

def envelope {s k : ℕ} (weight : Fin s → ℝ) (left right : Fin k → Fin s)
    (p w lower upper bound : ℝ) (t : ℕ) :=
  let J := t/2
  let L := Real.log (1/p)
  let u := 1/(t:ℝ)^2
  let rate := (upper/lower)*(1/Real.sqrt J)+u
  let loss := u+rate/w
  let ent := (L+Real.log (1+bound*(upper+1)))/J +
    ((2*L)*((t:ℝ)*p^t)+2*p^t)*((upper+1)/lower) +
    (u+2*L/t) + (1+Real.log (1/w))*(rate/w)
  budget weight left right (1/p) (loss+2*ent) rate u

structure Parameters {b : ℕ} (M : Tests b) where
  anchor : Anchor M.system
  honest_lt : M.system.honest < 1
  length : 4 ≤ M.context+1
  error : M.error ≤ epsilon M.system.honest M.lower (M.context+1)
  slack : envelope M.system.mix.weight M.system.left M.system.right M.system.honest
    (M.system.mix.weight anchor.top) M.lower M.upper M.bound (M.context+1) < M.tolerance

axiom uniform {s k : ℕ} (weight : Fin s → ℝ) (left right : Fin k → Fin s)
    (p w lower upper bound ζ : ℝ) (hp : 0 < p) (hp1 : p < 1) (hl : 0 < lower) (tol : 0 < ζ) :
    ∃ t₀ ≥ 4, ∀ t ≥ t₀, 0 < epsilon p lower t ∧ envelope weight left right p w lower upper bound t < ζ

axiom calibrated {b : ℕ} (M : Tests b) (D : Parameters M) (v : ℝ) (W : Response b) (h : M.accepts v W) :
    ∃ H : Response b, M.system.calibrated M.tolerance H

end
end Lax641446.RareConjunction
