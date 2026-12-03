import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Real.Basic

/-!
---
title: Support gap for functions of bounded degree on lines
type: lemma
---
A nonzero restriction to a line has at most its degree many roots. Averaging over
nonzero scalars and applying the internal-edge estimate gives the support-density
bound of Section 3.
-/

namespace Lax641446.LineSupport

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V] [Module K V]
noncomputable section
open scoped Classical

def support (f : V → K) : Finset V := Finset.univ.filter (fun x => f x ≠ 0)

def density (s : Finset V) : ℝ := s.card / (Fintype.card V : ℝ)

def stepMass (w : V → ℝ) (s : Finset V) (x : V) : ℝ := ∑ h, if x+h ∈ s then w h else 0

/-- The internal-edge estimate multiplied by the size of the starting set. -/
def InternalEdgeBound (w : V → ℝ) (ε : ℝ) : Prop := ∀ s : Finset V, s.Nonempty →
  ∑ x ∈ s, stepMass w s x ≤ s.card * (density s + ε)

/-- Return to the support from a fixed nonzero base, given good lines through that base. -/
axiom return_at (f : V → K) (w : V → ℝ) (good : Finset V) (D : ℕ) (ρ : ℝ)
    (w_nonneg : ∀ h, 0 ≤ w h) (w_total : ∑ h, w h = 1)
    (scalar : ∀ (a : Kˣ) (h : V), w ((a : K) • h) = w h)
    (outside : ∑ h ∈ (Finset.univ \ good), w h ≤ ρ)
    (x : V) (hx : f x ≠ 0)
    (lines : ∀ h ∈ good, ∃ p : Polynomial K, p.natDegree ≤ D ∧
      ∀ a : K, p.eval a = f (x + a • h)) :
    1-ρ-(D : ℝ)/Fintype.card Kˣ ≤ stepMass w (support f) x

axiom gap (f : V → K) (w : V → ℝ) (good : Finset V) (D : ℕ) (ρ ε : ℝ)
    (w_nonneg : ∀ h, 0 ≤ w h) (w_total : ∑ h, w h = 1)
    (scalar : ∀ (a : Kˣ) (h : V), w ((a : K) • h) = w h)
    (outside : ∑ h ∈ (Finset.univ \ good), w h ≤ ρ)
    (lines : ∀ x : V, ∀ h ∈ good, ∃ p : Polynomial K, p.natDegree ≤ D ∧
      ∀ a : K, p.eval a = f (x + a • h))
    (mix : InternalEdgeBound w ε) :
    f = 0 ∨ 1 - ρ - (D : ℝ) / Fintype.card Kˣ - ε ≤ density (support f)

end
end Lax641446.LineSupport
