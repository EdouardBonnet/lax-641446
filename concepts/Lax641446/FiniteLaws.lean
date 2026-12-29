import Lax641446.HistoryKernel

/-!
---
title: Factoring the conditional score integrals through finite patterns
type: theorem
---
Two draws with equal patterns admit the same simultaneous local rows.
Suppose their conditional comparison integrals agree on tests which
agree on corresponding scores. One fixed finite measure per pattern
then supplies the numerical table for all formulas.
-/
namespace Lax641446.FiniteLaws
open MeasureTheory Lax641446.GapReduction Lax641446.RoundedScores Lax641446.ScoreKeys
open Lax641446.UniformComparison Lax641446.ProgramBank Lax641446.ProgramPatterns
open Lax641446.ScoreWriters Lax641446.FundedHistory Lax641446.FormulaSchedule
open Lax641446.ComparisonTemplates Lax641446.HistoryKernel Lax641446.ScoreCells
open scoped Classical
noncomputable section
variable {L : Type} {d e k : ℕ}

def Match (v : L → Program d k) (u : L → Program e k) (w : Cube d) (x : Cube e) :=
  ∀ i, restrictBits (v i).names w=restrictBits (u i).names x

def Related (R : Cube d → Cube e → Prop) (s : Score d) (t : Score e) :=
  ∀ w x, R w x → s w=t x

def Agrees (R : Cube d → Cube e → Prop) (g : Score d → Score d → ℝ) (h : Score e → Score e → ℝ) :=
  ∀ s t s' t', Related R s s' → Related R t t' → g s t=h s' t'

def Test (g : Score d → Score d → ℝ) :=
  Measurable (Function.uncurry g) ∧ ∃ B : ℝ, ∀ x y, |g x y|≤B

axiom partners (v : L → Program d k) (u : L → Program e k) (same : pattern v=pattern u) :
    (∀ w, ∃ x, Match v u w x) ∧ (∀ x, ∃ w, Match v u w x)

variable {I J : Type} {b : Formula → ℕ}

abbrev Family (M : Menu I b k) (J : Type) :=
  ∀ F, Seed M J F → (Score (b F) → Score (b F) → ℝ) → ℝ

structure Invariant (M : Menu I b k) (J : Type) (K : Family M J) : Prop where
  finite : ∀ F z, ∃ μ : Measure (Score (b F) × Score (b F)), IsFiniteMeasure μ ∧
    ∀ g, Test g → K F z g=∫ p, g p.1 p.2 ∂μ
  congr : ∀ F z F' z', pattern (programs M J F z)=pattern (programs M J F' z') →
    ∀ g h, Test g → Test h → Agrees (Match (programs M J F z) (programs M J F' z')) g h →
      K F z g=K F' z' h

def mean [Fintype I] (M : Menu I b k) (J : Type) [Fintype J] (K : Family M J)
    (F : Formula) (g : Score (b F) → Score (b F) → ℝ) :=
  ∑ z : Seed M J F, (1/(Fintype.card (Seed M J F):ℝ))*K F z g

axiom numerical [Fintype I] (M : Menu I b k) (J : Type) [Fintype J]
    (K : Family M J) (ok : Invariant M J K) {a : ℕ}
    (fit : Fintype.card (Slots J I × Fin k)≤a) :
    ∃ N, ∀ F g, Test g → mean M J K F g=average M J fit N F g

axiom represents [Fintype I] {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}
    (V : Verified H E) (M : Menu I (fun F => (E F).bits) A.common.queries)
    (J : Type) [Fintype J] (K : Family M J) (ok : Invariant M J K)
    (eq : ∀ F g, Test g → (V.scheme F).raw g=mean M J K F g) : Represents V M

end
end Lax641446.FiniteLaws
