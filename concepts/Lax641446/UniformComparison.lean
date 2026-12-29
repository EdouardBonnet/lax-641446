import Lax641446.ProgramPatterns
import Lax641446.ComparisonWriters

/-!
---
title: Compiling uniform indices and finite numerical patterns
type: construction
---
A fixed finite pattern specifies the joint numerical experiment on
local rows. The names and the pattern number can depend on the formula.
A bijective index for the uniform seed gives rational weights with a
common denominator. The same pattern table then works for every formula.
-/
namespace Lax641446.UniformComparison
open MeasureTheory Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.KeyWriters
open Lax641446.MatrixEncoding Lax641446.ComparisonTemplates
noncomputable section
open scoped Classical

structure Numerical (P : Type) (a : ℕ) where
  dimension : ℕ
  law : P → Measure (Fin dimension → ℝ)
  finite : ∀ p, IsFiniteMeasure (law p)
  entry : P → Bool → (Fin dimension → ℝ) → Cube a → ℝ
  measurable : ∀ p side row, Measurable (fun v => entry p side v row)

variable {P : Type} [Fintype P] {a : ℕ} {X : Formula → Type} {b : Formula → ℕ}

structure Indexed (X : Formula → Type) (b : Formula → ℕ) (P : Type) (a : ℕ) where
  index : Lax641446.FiniteIndex.Code X
  pos : ∀ F, 0 < index.count F
  key : ∀ F, X F → P
  names : ∀ F, X F → Bool → Names (b F) a

def Read (D : Indexed X b P a) :=
  ∀ {α : Type} (c : α → BitString) (F : α → Formula), Polytime c encodeFormula F →
    ∀ u : ∀ x, X (F x), Lax641446.FiniteIndex.Reads D.index c F u →
      Polytime c unary (fun x => (Fintype.equivFin P (D.key (F x) (u x))).val) ∧
      ∀ side i, Polytime c unary (fun x => name (D.names (F x) (u x) side i))

def scheme (D : Indexed X b P a) (N : Numerical P a) (F : Formula) :
    Scheme (b F) a where
  seeds := D.index.count F
  patterns := Fintype.card P
  dimension := N.dimension
  weight _ := 1/(D.index.count F:ℚ)
  positive _ := by positivity
  normalized := by
    have h := D.pos F
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_div]
    apply mul_inv_cancel₀
    positivity
  pattern t := Fintype.equivFin P (D.key F ((D.index.num F).symm t))
  names t := D.names F ((D.index.num F).symm t)
  law p := N.law ((Fintype.equivFin P).symm p)
  finite p := N.finite _
  entry p := N.entry ((Fintype.equivFin P).symm p)
  measurable p := N.measurable _

axiom sampler (D : Indexed X b P a) (h : Read D) (N : Numerical P a) (R m : ℕ) :
    ∃ S : Lax641446.ComparisonWriters.Samples a R m, ∀ F,
      Lax641446.ComparisonWriters.Reads S (encodeFormula F) (scheme D N F)

end
end Lax641446.UniformComparison
