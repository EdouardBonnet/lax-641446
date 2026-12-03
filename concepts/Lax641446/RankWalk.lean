import Lax641446.CayleySpectrum
import Lax641446.EvaluationPencil
import Lax641446.LineSupport

/-!
---
title: The spatial spectral bound for the rank-one matrix direction law
type: lemma
---
The spatial walk samples a pencil index and two independent block vectors.
A nonzero field-linear functional is nonzero on one block of at least one
pencil generator. The pencil bounds the exceptional indices, and a nonzero
matrix entry imposes a nontrivial linear equation on the second block vector.
-/
namespace Lax641446.RankWalk
open Lax641446.CayleySpectrum Lax641446.MaskedWalk Lax641446.MaskedParity Lax641446.ExteriorSelection
open Lax641446.EntropyRounding Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.FiniteWeights
open scoped Classical BigOperators
noncomputable section

abbrev Vec (K : Type) (d : ℕ) := Fin d → K
abbrev Mat (K : Type) (d : ℕ) := Fin d → Fin d → K

def outer {K : Type} [Field K] {d : ℕ} (u : Vec K d) : Mat K d := fun i j => u i*u j

def span {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d) : Submodule K (Mat K d) :=
  Submodule.span K (Set.range (fun j => outer (u j)))

def atom {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d) (j : Fin m) : span u :=
  ⟨outer (u j),Submodule.subset_span ⟨j,rfl⟩⟩

abbrev Blocks {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d) (n : ℕ) := Fin n → Fin n → span u

def insertBlock {K U : Type} [Field K] [AddCommGroup U] [Module K U] {n : ℕ} (i k : Fin n) :
    U →ₗ[K] (Fin n → Fin n → U) :=
  (LinearMap.single K (fun _ : Fin n => Fin n → U) i).comp (LinearMap.single K (fun _ : Fin n => U) k)

def rankOne {K : Type} [Field K] {d m n : ℕ} (u : Fin m → Vec K d) (j : Fin m) (c e : Vec K n) : Blocks u n :=
  fun i k => (c i*e k) • atom u j

def sampledLaw {K A : Type} [Field K] [Fintype K] [AddCommGroup A] [Fintype A] [Module K A]
    {d m n : ℕ} (u : Fin m → Vec K d) (indices : Nonempty (Fin m)) (label : Blocks u n ≃ₗ[K] A) : Law A :=
  mapLaw (joint (uniform _ indices) (joint (uniform (Vec K n) inferInstance) (uniform (Vec K n) inferInstance)))
    (fun s => label (rankOne u s.1 s.2.2 s.2.1))

/-- A quadratic polynomial on the list is a linear functional on its outer products. -/
def Pencil {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d) (pencilRate : ℝ) : Prop :=
  ∀ Q : Module.Dual K (Mat K d), (∃ j, Q (outer (u j)) ≠ 0) →
    (𝔼 j, indicator (decide (Q (outer (u j))=0))) ≤ pencilRate

/-- Applying a matrix functional to outer products gives an element of the evaluated product space. -/
axiom evaluated {K : Type} [Field K] {m d : ℕ} (L : Submodule K (Fin m → K))
    (u : Fin m → Vec K d) (rows : ∀ i, (fun j => u j i) ∈ L) (rate : ℝ)
    (norm : EvaluationPencil.NormControl L rate) : Pencil u rate

/-- Choose evaluation functions so that the pencil contains the standard basis of the address space. -/
axiom columns {K : Type} [Field K] {m : ℕ} (L : Submodule K (Fin m → K)) (d : ℕ)
    (room : d ≤ Module.finrank K L) (rate : ℝ) (norm : EvaluationPencil.NormControl L rate) :
    ∃ u : Fin m → Vec K d, (∀ i, (fun j => u j i) ∈ L) ∧ (∀ i, ∃ j, u j = Pi.single i 1) ∧ Pencil u rate

structure Model {b : ℕ} (P : Presentation b) (μ : ℝ) where
  d : ℕ
  n : ℕ
  m : ℕ
  nonempty : Nonempty (Fin m)
  u : Fin m → Vec P.K d
  label : Blocks u n ≃ₗ[P.K] P.space
  directions : P.directions = sampledLaw u nonempty label
  pencilRate : ℝ
  evaluation : Submodule P.K (Fin m → P.K)
  rows : ∀ i, (fun j => u j i) ∈ evaluation
  standard : ∀ i, ∃ j, u j = Pi.single i 1
  norm : EvaluationPencil.NormControl evaluation pencilRate
  spatial : pencilRate+1/(Fintype.card P.K:ℝ) ≤ μ
  mask : 2/((Fintype.card P.Kˣ:ℝ)-2) ≤ μ
  bit : P.K →+ ZMod 2
  nontrivial_bit : ∃ a, bit a≠0

axiom spatial {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Model P μ) : Bounds P μ

axiom internal {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Model P μ) :
    Lax641446.LineSupport.InternalEdgeBound P.directions.weight μ

end
end Lax641446.RankWalk
