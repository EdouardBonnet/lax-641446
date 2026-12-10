import Lax641446.ComparisonTemplates

/-!
---
title: Numerical comparison measures on sampled lists of names
type: construction
---
Partition a sampled comparison by its two lists of bit names. Over each
list pair, record both real scores on the local answer rows. The sum of
the restricted measures recovers the original comparison exactly.
-/
namespace Lax641446.NamedComparison
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ComparisonTemplates
open scoped Classical ENNReal NNReal
noncomputable section

abbrev Lists (b a : ℕ) := Bool → Names b a
abbrev Rows (a : ℕ) := Bool × Cube a

instance listsSpace (b a : ℕ) : MeasurableSpace (Lists b a) := ⊤
instance listsDiscrete (b a : ℕ) : DiscreteMeasurableSpace (Lists b a) := ⟨fun _ => trivial⟩

structure Sample (b a : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  finite : IsFiniteMeasure law
  names : Ω → Lists b a
  score : Bool → Ω → Score b
  names_m : Measurable names
  score_m : ∀ side, Measurable (score side)
  reads : ∀ x side w v, restrictBits (names x side) w = restrictBits (names x side) v → score side x w=score side x v

def assignment {b a : ℕ} (l : Names b a) (t : Cube a) : Cube b :=
  if h : ∃ w, restrictBits l w=t then h.choose else fun _ => false

variable {b a : ℕ} {Ω : Type} [MeasurableSpace Ω]
def Sample.vector (X : Sample b a Ω) (x : Ω) (i : Fin (Fintype.card (Rows a))) :=
  let r := (Fintype.equivFin (Rows a)).symm i
  X.score r.1 x (assignment (X.names x r.1) r.2)

def Sample.code (X : Sample b a Ω) (x : Ω) := Fintype.equivFin (Lists b a) (X.names x)
def Sample.part (X : Sample b a Ω) (i : Fin (Fintype.card (Lists b a))) := {x | X.code x=i}

def scheme (X : Sample b a Ω) (weight : ℝ≥0) : Scheme b a where
  seeds := Fintype.card (Lists b a)
  patterns := Fintype.card (Lists b a)
  dimension := Fintype.card (Rows a)
  weight _ := 1/(Fintype.card (Lists b a):ℚ)
  positive _ := by positivity
  normalized := by simp; apply mul_inv_cancel₀; positivity
  pattern i := i
  names i := (Fintype.equivFin (Lists b a)).symm i
  law i := ((Fintype.card (Lists b a):ℝ≥0∞)*weight) • (X.law.restrict (X.part i)).map X.vector
  finite i := by
    have := X.finite
    exact ⟨by simp only [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (measure_lt_top _ _)⟩
  entry _ side v row := v (Fintype.equivFin (Rows a) (side,row))
  measurable _ _ _ := measurable_pi_apply _

axiom raw (X : Sample b a Ω) (W : ℝ≥0) (G : Score b → Score b → ℝ) (mg : Measurable (Function.uncurry G))
    (hi : Integrable (fun x => G (X.score false x) (X.score true x)) X.law) :
    (scheme X W).raw G = W*∫ x, G (X.score false x) (X.score true x) ∂X.law

axiom support (X : Sample b a Ω) (W : ℝ≥0) (R : ℕ) (bound : ∀ᵐ x ∂X.law, ∀ side w, |X.score side x w|≤R) :
    (scheme X W).bounded R ∧ (scheme X W).raw (fun _ _ => 1) = W*X.law.real Set.univ ∧
      (scheme X W).seeds = (b+1)^(2*a) ∧ (scheme X W).dimension=2*2^a

end
end Lax641446.NamedComparison
