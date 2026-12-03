import Lax641446.ProductMixing
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.ZMod.Basic

/-!
---
title: The exchangeable parity sampler on field positions and nonzero masks
type: construction
---
Sample four distinct field times, a direction, a uniform origin and a uniform
nonzero mask. At each time, use its inverse Lagrange denominator as a mask
multiplier. Each position is uniform and line polynomials of degree at most 2
give even parity for every sample.
-/

namespace Lax641446.MaskedParity

open Lax641446.ExteriorSelection Lax641446.TagDichotomy Lax641446.FourCalibration
open Lax641446.PrefixLaws Lax641446.EntropyRounding
open scoped Classical BigOperators
noncomputable section

abbrev Times (K : Type) := Fin 4 ↪ K

def denominator {K : Type} [Field K] (t : Times K) (i : Fin 4) :=
  ∏ j ∈ Finset.univ.erase i, (t i-t j)

def weight {K : Type} [Field K] (t : Times K) (i : Fin 4) : Kˣ :=
  (Units.mk0 (denominator t i) (Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (fun eq => (Finset.mem_erase.mp hj).1 (t.injective eq).symm)))⁻¹

/-- The field, the matrix space, the direction distribution, and the numbering of bit positions. -/
structure Presentation (b : ℕ) where
  K : Type
  space : Type
  [field : Field K]
  [charTwo : CharP K 2]
  [finiteK : Fintype K]
  [group : AddCommGroup space]
  [finiteSpace : Fintype space]
  [module : Module K space]
  fourTimes : Nonempty (Times K)
  directions : Law space
  label : (space × Kˣ) ≃ Fin b

attribute [instance] Presentation.field Presentation.charTwo Presentation.finiteK
  Presentation.group Presentation.finiteSpace Presentation.module

namespace Presentation

variable {b : ℕ} (P : Presentation b)

abbrev Seed := (Times P.K × P.space) × (P.space × P.Kˣ)

def raw : Law P.Seed := joint (joint (uniform _ P.fourTimes) P.directions) (uniform _ inferInstance)

def position (t : Times P.K) (h : P.space) (i : Fin 4) : (P.space × P.Kˣ) ≃ Fin b :=
  ((Equiv.addRight (t i • h)).prodCongr (Equiv.mulRight (weight t i))).trans P.label

def four : Four b where
  seeds := Fintype.card P.Seed
  law := mapLaw P.raw (Fintype.equivFin P.Seed)
  query e i :=
    let s := (Fintype.equivFin P.Seed).symm e
    P.position s.1.1 s.1.2 i s.2

def encode (ℓ : P.K →+ ZMod 2) (f : P.space → P.K) (i : Fin b) : Bool :=
  let x := P.label.symm i
  decide (ℓ ((x.2:P.K)*f x.1) ≠ 0)

axiom marginals (i : Fin 4) (f : Fin b → ℝ) :
    mean P.four.law (fun e => f (P.four.query e i)) = 𝔼 a, f a

axiom exchangeable : Lax641446.ProductMixing.Exchangeable P.four

axiom parity (ℓ : P.K →+ ZMod 2) (f : P.space → P.K)
    (lines : ∀ x h, 0 < P.directions.weight h → ∃ p : Polynomial P.K,
      p.natDegree ≤ 2 ∧ ∀ a : P.K, p.eval a = f (x+a • h))
    (e : Fin P.four.seeds) (pos : 0 < P.four.law.weight e) :
    odd (fun i => P.encode ℓ f (P.four.query e i))=false

end Presentation
end
end Lax641446.MaskedParity
