import Lax641446.TagDichotomy
import Lax641446.SignedRectangles

/-!
---
title: Decoding one assignment for all ordinary bit tests
type: lemma
---
At a bit with opposite literal values, the valuation chooses exactly one response.
The same decoded assignment serves every test. A uniform target equals its response
vector with probability $2^{-L}$ even when some of the $L$ bit names are repeated.
-/

namespace Lax641446.OrdinaryDecoding

open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.FiniteWeights
open scoped Classical
noncomputable section

def literal {b : ℕ} (q : Fin b) (a : Bool) : Predicate b := fun y => decide (y q = a)

def tag {b : ℕ} (H : Response b) (q : Fin b) := decide (H (literal q false) = H (literal q true))

def decoded {b : ℕ} (H : Response b) : Assignment b := fun q => H (literal q true)

def fraction {b : ℕ} (f : Fin b → Bool) : ℝ := (∑ q, indicator (f q))/b

def baseSign {b : ℕ} (H : Response b) (i : Fin b) := H (literal i false)

def sumSign {b : ℕ} (H : Response b) (i j : Fin b) :=
  H (fun y => decide ((y i ^^ y j) = false))

def nontags (mix ζ : ℝ) := 7*mix+208*ζ
def classBound (mix ζ : ℝ) := 2*(3*nontags mix ζ+6*ζ)
def rectangleBound (mix ζ : ℝ) := 2*(3*mix+52*ζ+4*nontags mix ζ)+mix

/-- Four-literal comparison and mixing estimates, and the class and rectangle
estimates from the sum-literal experiment in the case of few non-tags. -/
structure TagTests {b : ℕ} (S : Primitive b) (ζ : ℝ) where
  bits_pos : 0 < b
  mixing : ℝ
  mixing_small : mixing ≤ 1/10^6
  tolerance_pos : 0 ≤ ζ
  tolerance_small : ζ ≤ 1/10^8
  four : TagDichotomy.Four b
  signs : ∀ H, S.calibrated ζ H →
    four.Evidence (fun q a => H (literal q a)) (fraction (tag H)) mixing ζ
  sum_estimates : ∀ H, S.calibrated ζ H → 1-fraction (tag H) ≤ nontags mixing ζ →
    (∀ s, 1/4 ≤ SignedRectangles.classMass (baseSign H) s) ∧
    (∀ s, SignedRectangles.classError (baseSign H) (sumSign H) s ≤ classBound mixing ζ) ∧
    SignedRectangles.rectError (sumSign H) ≤ rectangleBound mixing ζ

axiom sparse_tags {b : ℕ} (S : Primitive b) (ζ : ℝ) (tests : TagTests S ζ)
    (H : Response b) (cal : S.calibrated ζ H) : fraction (tag H) ≤ 416*ζ

structure Test (b : ℕ) where
  seeds : ℕ
  law : Law (Fin seeds)
  arity : ℕ
  query : Fin seeds → Fin arity → Fin b
  passes : Fin seeds → (Fin arity → Bool) → Bool

namespace Test
variable {b : ℕ} (T : Test b)

def answers (y : Assignment b) (e : Fin T.seeds) : Fin T.arity → Bool := fun i => y (T.query e i)

def event (e : Fin T.seeds) (a : Fin T.arity → Bool) : Predicate b :=
  fun y => T.passes e a && decide (a = T.answers y e)

def joint (f : Fin T.seeds → (Fin T.arity → Bool) → ℝ) : ℝ :=
  ∑ e, T.law.weight e*((∑ a, f e a)/(2:ℝ)^T.arity)

def accept (y : Assignment b) := ∑ e, T.law.weight e*indicator (T.passes e (T.answers y e))

def orderError (H : Response b) (i : Fin T.arity) : ℝ :=
  T.joint (fun e a => indicator (H (T.event e a) && !(H (literal (T.query e i) (a i)))))

def queryMass (i : Fin T.arity) (f : Fin b → Bool) : ℝ :=
  ∑ e, T.law.weight e * indicator (f (T.query e i))

end Test

/-- Indices of the ordinary tests in the primitive family, their true sampling laws,
the soundness gap on bit assignments, and the bound on the fraction of base tags. -/
structure Checks {b : ℕ} (S : Primitive b) (ζ : ℝ) where
  count : ℕ
  test : Fin count → Test b
  B : ℝ
  nonnegative : 0 ≤ B
  eta : ℝ
  zeroType : Fin S.types
  zeroTarget : S.target zeroType = 0
  zeroLaw : ∀ H : Response b, mass (S.law zeroType).weight H = indicator (H (fun _ => false))
  matchType : Fin count → Fin S.types
  matchTarget : ∀ j, S.target (matchType j) = 1/(2:ℝ)^(test j).arity
  matchLaw : ∀ j H, mass (S.law (matchType j)).weight H =
    (test j).joint (fun e a => indicator (H ((test j).event e a)))
  comparison : ∀ j, Fin (test j).arity → Fin S.orders
  comparisonLaw : ∀ j i (H : Response b), (test j).orderError H i =
    ∑ v, (S.pair (comparison j i)).weight v*indicator (H v.1 && !(H v.2))
  marginal : ∀ j i f, (test j).queryMass i f ≤ B*fraction f
  tagTests : TagTests S ζ
  slack : ∀ j, (2:ℝ)^(test j).arity*(1+(test j).arity+416*(test j).arity*B)*ζ < eta
  rejects : ∀ y, ∃ j, eta ≤ 1-(test j).accept y

axiom obstruction {b : ℕ} (S : Primitive b) (ζ : ℝ) (tests : Checks S ζ) :
    ¬ ∃ H, S.calibrated ζ H

end
end Lax641446.OrdinaryDecoding
