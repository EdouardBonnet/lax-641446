import Lax641446.ConditionalComparisons
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
---
title: Entropy retained when clipping the actual prefix density
type: lemma
---
Clipping the conditional density first at the value on the constant-one
predicate and then at the honest reciprocal gives a bounded valuation.
On a prefix of very small likelihood the posterior contributes a
correspondingly small weight to the entropy loss.
-/

namespace Lax641446.EntropyClipping

open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.ConditionalComparisons
open Lax641446.EntropyRounding
noncomputable section

def phi (x : ℝ) := x*Real.log x

def stepLoss (u rate weight : ℝ) := u+rate/weight

def entropyLoss (shortfall beta lowerZ u cap rate weight : ℝ) :=
  shortfall + beta*(Real.log (1/beta)+2)/lowerZ +
    (1+Real.log (1/beta))*u+(1+Real.log cap)*(rate/weight)

/-- Quantities chosen from the numerical type and comparison data, before drawing a prefix. -/
structure Window {b : ℕ} (M : Tests b) where
  anchor : Anchor M.system
  j : ℕ
  m : ℕ
  length : j+m = M.context
  honest_le : M.system.honest ≤ 1
  beta : ℝ
  beta_pos : 0 < beta
  beta_le : beta ≤ 1
  lowerZ : ℝ
  lowerZ_pos : 0 < lowerZ
  shortfall : ℝ
  rate : ℝ
  small :
    let A := 1/M.system.honest
    let w := M.system.mix.weight anchor.top
    let u := M.error/(M.lower*M.p)
    let loss := stepLoss u rate w
    let entropy := entropyLoss shortfall beta lowerZ u (1/w) rate w
    (∑ s, (loss+2*entropy+rate)/(A*M.system.mix.weight s)) +
      (∑ k, ((loss+2*entropy)/M.system.mix.weight (M.system.left k) +
        (loss+2*entropy)/M.system.mix.weight (M.system.right k)+u)/A) < M.tolerance

/-- Three estimates preceding clipping in the proof of the rare-event criterion. -/
structure Rates {b : ℕ} (M : Tests b) (D : Window M) (W : Response b) : Prop where
  normalizes : D.lowerZ ≤ normalizer (mixture M.system) W D.j D.m
  entropy :
    let P := mixture M.system
    let f := density P W D.m
    mean (conditioned P W D.j D.m (D.lowerZ_pos.trans_le normalizes))
      (fun a => mean P (fun r => phi (f a r))) ≥ Real.log (1/M.system.honest)-D.shortfall
  types : ∀ s,
    let P := mixture M.system
    let f := density P W D.m
    mean (conditioned P W D.j D.m (D.lowerZ_pos.trans_le normalizes))
      (fun a => |M.system.mix.weight s * mean (M.system.law s) (f a) -
        M.system.mix.weight s * (1/M.system.honest) * M.system.target s|) ≤ D.rate

axiom profile {b : ℕ} (M : Tests b) (D : Window M) (v : ℝ) (W : Response b)
    (accepts : M.accepts v W) (rates : Rates M D W) : Nonempty (Profile M.system M.tolerance)

end
end Lax641446.EntropyClipping
