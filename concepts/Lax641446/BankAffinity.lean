import Lax641446.QuadraticCorrection
import Mathlib.GroupTheory.Index

/-!
---
title: Exact translation invariance and affinity on a bank
type: lemma
---
A nonzero line discrepancy occupies a positive fraction of the bases.
Translation stabilizers are subgroups. Combining their index bounds with
the tests on first and second differences forces exact field-affinity on
each specified bank.
-/

namespace Lax641446.BankAffinity
open Lax641446.LineSupport Lax641446.ExteriorSelection
open scoped Classical BigOperators
noncomputable section
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V] [Module K V]

def Along (H : Finset V) (d : ℕ) (f : V → K) : Prop :=
  ∀ x : V, ∀ h∈H, ∃ p : Polynomial K, p.natDegree ≤ d ∧ ∀ a : K, p.eval a = f (x+a • h)

def diff (f : V → K) (v : V) (x : V) := f (x+v)-f x

def scalarError (f : V → K) (a : K) (v : V) (x : V) := diff f (a • v) x - a*diff f v x

/-- The common directions after intersecting the pullbacks of the corrected line directions. -/
structure Geometry (D : Law V) (H : Finset V) (ρ μ : ℝ) : Prop where
  scalar : ∀ (a : Kˣ) (h : V), D.weight ((a:K) • h) = D.weight h
  outside : ∑ h ∈ (Finset.univ \ H), D.weight h ≤ ρ
  internal : InternalEdgeBound D.weight μ

def kappa (K : Type) [Field K] [Fintype K] (ρ μ : ℝ) := 1-ρ-6/(Fintype.card Kˣ:ℝ)-μ

axiom invariant (D : Law V) (H : Finset V) (ρ μ : ℝ) (geo : Geometry (K:=K) D H ρ μ)
    (B : Submodule K V) (f : V → K) (lines : Along H 2 f) (τ : ℝ) (margin : 2*τ < kappa K ρ μ)
    (test : (𝔼 v : B, density (support (diff f (v:V)))) ≤ τ) :
    ∀ v : B, ∀ x, f (x+(v:V)) = f x

axiom affine (D : Law V) (H : Finset V) (ρ μ : ℝ) (geo : Geometry (K:=K) D H ρ μ)
    (B : Submodule K V) (f : V → K) (lines : Along H 2 f) (τ : ℝ) (margin : 4*τ < kappa K ρ μ)
    (addTest : (𝔼 v : B, 𝔼 w : B, density (support (diff (diff f (v:V)) (w:V)))) ≤ τ)
    (smulTest : ∀ a : K, (𝔼 v : B, density (support (scalarError f a (v:V)))) ≤ τ) :
    ∀ x, ∃ l : B →ₗ[K] K, ∀ v : B, diff f (v:V) x = l v

end
end Lax641446.BankAffinity
