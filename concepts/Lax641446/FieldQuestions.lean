import Lax641446.QuadraticCorrection
import Lax641446.OrdinaryDecoding

/-!
---
title: Testing a field oracle through its complete nonzero mask vector
type: construction
---
Each field query is replaced by all nonzero masks at its position. The
binary test checks that every mask vector encodes a field element and
applies the field test to the decoded answers. The public line test queries
every time on a line from a uniform base in a sampled matrix direction.
-/

namespace Lax641446.FieldQuestions
open Lax641446.MaskedParity Lax641446.ExteriorSelection Lax641446.FourCalibration
open Lax641446.QuadraticLines Lax641446.OrdinaryDecoding Lax641446.EntropyRounding Lax641446.CleanRelations Lax641446.PrefixLaws
open scoped Classical BigOperators
noncomputable section

variable {b : ℕ} (P : Presentation b)

structure Questions where
  seeds : ℕ
  law : Law (Fin seeds)
  arity : ℕ
  query : Fin seeds → Fin arity → P.space
  check : Fin seeds → (Fin arity → P.K) → Prop

def Uniform (T : Questions P) : Prop :=
  ∀ i (g : P.space → ℝ), mean T.law (fun e => g (T.query e i)) = 𝔼 x, g x

def rejection (T : Questions P) (f : P.space → P.K) : ℝ :=
  eventProb T.law (fun e => ¬T.check e (fun i => f (T.query e i)))

def word {K : Type} [Field K] (ℓ : K →+ ZMod 2) (z : K) (m : Kˣ) : Bool := decide (ℓ ((m:K)*z)≠0)

def decode {K : Type} [Field K] (ℓ : K →+ ZMod 2) (v : Kˣ → Bool) : K :=
  if h : ∃ z, word ℓ z = v then h.choose else 0

def decodedOracle (ℓ : P.K →+ ZMod 2) (y : Fin b → Bool) (x : P.space) :=
  decode ℓ (fun m => y (P.label (x,m)))

def binary (ℓ : P.K →+ ZMod 2) (T : Questions P) : Test b :=
  let ix := Fintype.equivFin (Fin T.arity × P.Kˣ)
  { seeds := T.seeds, law := T.law, arity := Fintype.card (Fin T.arity × P.Kˣ)
    query := fun e j => P.label (T.query e (ix.symm j).1,(ix.symm j).2)
    passes := fun e v =>
      let ans := fun i (m : P.Kˣ) => v (ix (i,m))
      decide ((∀ i, ∃ z, word ℓ z = ans i) ∧ T.check e (fun i => decode ℓ (ans i))) }

def lineTest : Questions P :=
  let id := Fintype.equivFin (P.space × P.space)
  let time := Fintype.equivFin P.K
  { seeds := Fintype.card (P.space × P.space)
    law := mapLaw (joint (uniform _ inferInstance) P.directions) id
    arity := Fintype.card P.K
    query := fun e i => (id.symm e).1 + time.symm i • (id.symm e).2
    check := fun _ v => ∃ p : Polynomial P.K, p.natDegree ≤ 2 ∧ ∀ s : P.K, p.eval s = v (time s) }

axiom line_uniform : Uniform P (lineTest P)

axiom line_rejection (f : P.space → P.K) : rejection P (lineTest P) f = failure P.directions f

axiom line_accepts (f : P.space → P.K) (lines : ∀ x h, 0 < P.directions.weight h → Line f x h)
    (e : Fin (lineTest P).seeds) (pos : 0 < (lineTest P).law.weight e) :
    (lineTest P).check e (fun i => f ((lineTest P).query e i))

axiom marginal (ℓ : P.K →+ ZMod 2) (T : Questions P) (unif : Uniform P T)
    (i : Fin (binary P ℓ T).arity) (f : Fin b → Bool) :
    (binary P ℓ T).queryMass i f ≤ (Fintype.card P.Kˣ:ℝ)*fraction f

axiom decode_rejection (ℓ : P.K →+ ZMod 2) (T : Questions P) (y : Fin b → Bool) :
    rejection P T (decodedOracle P ℓ y) ≤ 1-(binary P ℓ T).accept y

axiom encode_accepts (ℓ : P.K →+ ZMod 2) (nontrivial : ∃ v, ℓ v ≠ 0) (T : Questions P)
    (f : P.space → P.K) (e : Fin T.seeds) (yes : T.check e (fun i => f (T.query e i))) :
    (binary P ℓ T).passes e ((binary P ℓ T).answers (P.encode ℓ f) e) = true

axiom perturb (T : Questions P) (unif : Uniform P T) (f g : P.space → P.K) :
    rejection P T g ≤ rejection P T f +
      T.arity*Lax641446.LineSupport.density (Finset.univ.filter (fun x => g x≠f x))

end
end Lax641446.FieldQuestions
