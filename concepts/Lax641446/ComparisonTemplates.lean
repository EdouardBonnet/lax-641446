import Lax641446.FormulaDemand
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
---
title: Compiling local comparison tables and summing their measures
type: construction
---
A public seed fixes the numerical pattern and both lists of bit names.
The pattern produces two real tables on the formal answer rows. Their
joint rounded outcome gives the two semantic keys. A finite family of
comparisons can be combined by selecting one component uniformly and
rescaling its numerical measure.
-/
namespace Lax641446.ComparisonTemplates
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.NumericalExperiments
open Lax641446.FiniteWeights
open scoped Classical ENNReal
noncomputable section

structure Scheme (b a : ℕ) where
  seeds : ℕ
  patterns : ℕ
  dimension : ℕ
  weight : Fin seeds → ℚ
  positive : ∀ i, 0≤weight i
  normalized : ∑ i, weight i=1
  pattern : Fin seeds → Fin patterns
  names : Fin seeds → Bool → Names b a
  law : Fin patterns → Measure (Fin dimension → ℝ)
  finite : ∀ t, IsFiniteMeasure (law t)
  entry : Fin patterns → Bool → (Fin dimension → ℝ) → Cube a → ℝ
  measurable : ∀ t side row, Measurable (fun v => entry t side v row)

def Scheme.score {b a : ℕ} (U : Scheme b a) (side : Bool) (s : Fin U.seeds) (v : Fin U.dimension → ℝ) : Score b :=
  fun w => U.entry (U.pattern s) side v (restrictBits (U.names s side) w)
def Scheme.raw {b a : ℕ} (U : Scheme b a) (G : Score b → Score b → ℝ) :=
  ∑ s, (U.weight s:ℝ)*∫ v, G (U.score false s v) (U.score true s v) ∂U.law (U.pattern s)
def Scheme.bounded {b a : ℕ} (U : Scheme b a) (R : ℕ) :=
  ∀ s, ∀ᵐ v ∂U.law (U.pattern s), ∀ side w, |U.score side s v w|≤R

abbrev Tables (a g : ℕ) := Bool → Cube a → Fin g

def index {b a g : ℕ} (names : Names b a) (t : Cube a → Fin g) : Key b a g :=
  ⟨evaluate (names,t),⟨(names,t),rfl⟩⟩

def template {b k : ℕ} (C : Coding b k) (U : Scheme b C.arity) : Template (k*k) where
  seeds := U.seeds
  patterns := U.patterns
  dimension := U.dimension
  slots := Fintype.card (Tables C.arity (2*C.radius*C.mesh+1))
  seed := U.weight
  nonnegative := U.positive
  normalized := U.normalized
  pattern := U.pattern
  law := U.law
  finite := U.finite
  outcome t v := Fintype.equivFin _ (fun side row => gridIndex C.radius C.mesh (U.entry t side v row) : Tables C.arity _)
  measurable t := (measurable_of_finite _).comp (measurable_pi_lambda _ (fun side => measurable_pi_lambda _ fun row =>
    (Lax641446.ScoreKeys.grid_measurable C.radius C.mesh).comp (U.measurable t side row)))
  key s j := let out := (Fintype.equivFin (Tables C.arity (2*C.radius*C.mesh+1))).symm j
             finProdFinEquiv (C.number (index (U.names s false) (out false)),C.number (index (U.names s true) (out true)))

axiom joint_keys {b k : ℕ} (C : Coding b k) (U : Scheme b C.arity) (s : Fin U.seeds) (v : Fin U.dimension → ℝ) :
    finProdFinEquiv (C.round (U.score false s v),C.round (U.score true s v)) = (template C U).result s v

axiom support {b k : ℕ} (C : Coding b k) (U : Scheme b C.arity) (bound : U.bounded C.radius) :
    (∀ side s, Measurable (U.score side s)) ∧
    (∀ s, ∀ᵐ v ∂U.law (U.pattern s), C.Local (U.score false s v) ∧ C.Local (U.score true s v)) ∧
    ∀ s w, Integrable (fun v => |U.score false s v w-U.score true s v w|) (U.law (U.pattern s))

def embed {n d : ℕ} (x : Fin n → ℝ) : Fin d → ℝ := fun i => if h : i.val<n then x ⟨i.val,h⟩ else 0
def restrict {n d : ℕ} (room : n≤d) (x : Fin d → ℝ) : Fin n → ℝ := fun i => x (i.castLE room)
def dimension {b a m : ℕ} (U : Fin m → Scheme b a) := Finset.univ.sup (fun i => (U i).dimension)
theorem fits {b a m : ℕ} (U : Fin m → Scheme b a) (i : Fin m) : (U i).dimension≤dimension U :=
  Finset.le_sup (f := fun i => (U i).dimension) (Finset.mem_univ i)

abbrev Seeds {b a m : ℕ} (U : Fin m → Scheme b a) := (i : Fin m) × Fin (U i).seeds
abbrev Patterns {b a m : ℕ} (U : Fin m → Scheme b a) := (i : Fin m) × Fin (U i).patterns

/-- Number the components consecutively, retaining the inner seed order. -/
def splitSeed {b a m : ℕ} (U : Fin m → Scheme b a) : Fin (Fintype.card (Seeds U)) ≃ Seeds U :=
  (finCongr (by simp [Seeds] : Fintype.card (Seeds U) = ∑ i, (U i).seeds)).trans
    (finSigmaFinEquiv (n:=fun i => (U i).seeds)).symm

def componentLaw {b a m : ℕ} (U : Fin m → Scheme b a) (t : Patterns U) : Measure (Fin (dimension U) → ℝ) :=
  (m:ℝ≥0∞) • ((U t.1).law t.2).map (embed (d := dimension U))

def componentEntry {b a m : ℕ} (U : Fin m → Scheme b a) (t : Patterns U) (side : Bool)
    (v : Fin (dimension U) → ℝ) (row : Cube a) :=
  (U t.1).entry t.2 side (restrict (fits U t.1) v) row

def combine {b a m : ℕ} (hm : 0<m) (U : Fin m → Scheme b a) : Scheme b a where
  seeds := Fintype.card (Seeds U)
  patterns := Fintype.card (Patterns U)
  dimension := dimension U
  weight i := let s := (splitSeed U) i
              (U s.1).weight s.2/m
  positive i := div_nonneg ((U _).positive _) (Nat.cast_nonneg m)
  normalized := by
    rw [((splitSeed U)).sum_comp (fun s => (U s.1).weight s.2/m),Fintype.sum_sigma]
    simp only [←Finset.sum_div,Scheme.normalized]
    have ne : (m:ℚ)≠0 := by positivity
    simp [ne]
  pattern i := let s := (splitSeed U) i
               Fintype.equivFin (Patterns U) ⟨s.1,(U s.1).pattern s.2⟩
  names i := let s := (splitSeed U) i
             (U s.1).names s.2
  law i := componentLaw U ((Fintype.equivFin (Patterns U)).symm i)
  finite i := by
    let t := (Fintype.equivFin (Patterns U)).symm i
    have := (U t.1).finite t.2
    change IsFiniteMeasure ((m:ℝ≥0∞) • ((U t.1).law t.2).map _)
    exact ⟨by simp only [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  entry i := componentEntry U ((Fintype.equivFin (Patterns U)).symm i)
  measurable i side row := ((U _).measurable _ side row).comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)

axiom sum {b a m : ℕ} (hm : 0<m) (U : Fin m → Scheme b a) (G : Score b → Score b → ℝ)
    (mg : Measurable (Function.uncurry G)) :
    (combine hm U).raw G = ∑ j, (U j).raw G

axiom bounded_sum {b a m : ℕ} (hm : 0<m) (U : Fin m → Scheme b a) (R : ℕ) (bounds : ∀ i, (U i).bounded R) :
    (combine hm U).bounded R

end
end Lax641446.ComparisonTemplates
