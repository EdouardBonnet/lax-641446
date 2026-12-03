import Lax641446.TripleCalibration

/-!
---
title: From sum-literal comparisons to independent rectangle tests
type: lemma
---
Swap the first two columns of the signed four-occurrence experiment.
The two odd-product estimates bound rectangle failure with correlated
row and column pairs. Replacing each pair by independent indices costs
at most half the mixing error in failure probability.
-/

namespace Lax641446.SumRectangles

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws
open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446.FiniteWeights
open scoped Classical BigOperators
noncomputable section

def cross {q : ℕ} (D : Four q) : Four (q*q) where
  seeds := D.seeds*D.seeds
  law := mapLaw (joint D.law D.law) finProdFinEquiv
  query e i := finProdFinEquiv (D.query (finProdFinEquiv.symm e).1 i,D.query (finProdFinEquiv.symm e).2 i)

def sums {b q : ℕ} (Y : Fin q → Fin q → Bool → Predicate b) (e : Fin (q*q)) :=
  Y (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2

def Exchangeable {q : ℕ} (D : Four q) : Prop := ∀ g : (Fin 4 → Fin q) → ℝ,
  mean D.law (fun e => g (fun i => D.query e (Equiv.swap 0 1 i))) = mean D.law (fun e => g (D.query e))

axiom bounds {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (Y : Fin q → Fin q → Bool → Predicate b) (base : FourCalibration.Laws S D L)
    (triple : TripleCalibration.Laws S L Y) (four : FourCalibration.Laws S (cross D) (sums Y))
    (μ ζ : ℝ) (μ₀ : μ ≤ 1/10^6) (ζ₀ : 0 ≤ ζ) (ζ₁ : ζ ≤ 1/10^8)
    (mix : Mixing D μ) (mixSum : Mixing (cross D) μ) (swap : Exchangeable D)
    (H : Response b) (cal : S.calibrated ζ H)
    (most : 1-tagFraction (fun i a => H (L i a)) ≤ 7*μ+208*ζ) :
    let B := fun i => H (L i false)
    let F := fun i j => H (Y i j false)
    let e := 7*μ+208*ζ
    (∀ s, 1/4 ≤ SignedRectangles.classMass B s) ∧
    (∀ s, SignedRectangles.classError B F s ≤ 2*(3*e+6*ζ)) ∧
    SignedRectangles.rectError F ≤ 2*(3*μ+52*ζ+4*e)+μ

end
end Lax641446.SumRectangles
