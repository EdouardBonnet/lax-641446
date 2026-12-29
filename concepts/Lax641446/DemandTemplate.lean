import Lax641446.PrimaryScoreCoordinates
import Lax641446.PresentedTrials

/-!
---
title: The finite numerical template for the independent demand slots
type: construction
---
A discrete seed draws one public program per slot. Only the Boolean
truth tables enter the numerical pattern. Conditional on that pattern,
the amplitude vector produces a single local rounded table. The bit
names enter once, when the local table is turned into a semantic key.
-/
namespace Lax641446.DemandTemplate
open MeasureTheory Lax641446.NumericalExperiments Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.FiniteWeights Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.PrefixLaws
open scoped Classical
noncomputable section

abbrev Seeds (d n : ℕ) := Fin n → Fin d
abbrev Pattern (k n : ℕ) := Fin n → Cube k → Bool
abbrev LocalTable (a g : ℕ) := Cube a → Fin g
def decodeSeed (d n : ℕ) : Fin (Fintype.card (Seeds d n)) ≃ Seeds d n :=
  (finCongr (by simp [Seeds] : Fintype.card (Seeds d n) = d^n)).trans finFunctionFinEquiv.symm

def names {b k d n a : ℕ} (draw : Fin d → Program b k) (s : Seeds d n) : Names b a :=
  fun i => if h : i.val<n*k then
    let j := finProdFinEquiv.symm (⟨i.val,h⟩ : Fin (n*k))
    (draw (s j.1)).names j.2
  else none

def numerical {k a : ℕ} (ss : List ℝ) (fit : ss.length*k≤a) (p : Pattern k ss.length)
    (v : Fin ss.length → ℝ) (row : Cube a) :=
  ∑ j, ss.get j*v j*indicator (p j (fun i => row ((finProdFinEquiv (j,i)).castLE fit)))

def score {b k d : ℕ} (ss : List ℝ) (draw : Fin d → Program b k) (s : Seeds d ss.length)
    (v : Fin ss.length → ℝ) : Score b := addSlots ss (fun i => (draw (s i)).eval) v 0

def predicateLaw {b k d : ℕ} (hd : 0<d) (draw : Fin d → Program b k) :=
  mapLaw (Lax641446.FourCalibration.uniform (Fin d) ⟨⟨0,hd⟩⟩) (fun i => (draw i).eval)

theorem numerical_m {k a : ℕ} (ss : List ℝ) (fit : ss.length*k≤a) (p : Pattern k ss.length) (row : Cube a) :
    Measurable (fun v => numerical ss fit p v row) :=
  Finset.measurable_fun_sum _ fun j _ => (measurable_const.mul (measurable_pi_apply j)).mul measurable_const

def template {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) : Template q where
  seeds := Fintype.card (Seeds d ss.length)
  patterns := Fintype.card (Pattern k ss.length)
  slots := Fintype.card (LocalTable C.arity (2*C.radius*C.mesh+1))
  dimension := ss.length
  seed _ := 1/(Fintype.card (Seeds d ss.length):ℚ)
  nonnegative _ := by positivity
  normalized := by
    have nd : (d:ℚ)≠0 := by positivity
    simp [nd]
  pattern s := Fintype.equivFin _ (fun i => (draw (decodeSeed d ss.length s i)).test : Pattern k ss.length)
  law _ := Measure.pi (fun _ : Fin ss.length => amplitude)
  finite _ := by
    have : IsProbabilityMeasure amplitude := ⟨amplitudeMass⟩
    infer_instance
  outcome t v := Fintype.equivFin (LocalTable C.arity (2*C.radius*C.mesh+1))
    (fun row => gridIndex C.radius C.mesh (numerical ss fit ((Fintype.equivFin _).symm t) v row))
  measurable t := (measurable_of_finite _).comp (measurable_pi_lambda _ fun row =>
    (Lax641446.ScoreKeys.grid_measurable C.radius C.mesh).comp (numerical_m ss fit _ row))
  key s j := let desc := (names draw (decodeSeed d ss.length s),(Fintype.equivFin (LocalTable C.arity (2*C.radius*C.mesh+1))).symm j)
             C.number ⟨evaluate desc,⟨desc,rfl⟩⟩

axiom counts {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) :
    let X := template C ss hd draw fit
    X.seeds=d^ss.length ∧ X.patterns=(2^(2^k))^ss.length ∧ X.slots=(2*C.radius*C.mesh+1)^(2^C.arity) ∧
      0<X.seeds ∧ (∀ s, X.seed s=1/(d^(ss.length):ℕ)) ∧ total X.experiment.law=1

axiom key {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (s : Fin (Fintype.card (Seeds d ss.length))) (v : Fin ss.length → ℝ) :
    C.round (score ss draw (decodeSeed d ss.length s) v) = (template C ss hd draw fit).result s v

axiom local_score {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (room : radius ss≤C.radius) (s : Seeds d ss.length) :
    Measurable (score ss draw s) ∧ ∀ᵐ v ∂Measure.pi (fun _ : Fin ss.length => amplitude), C.Local (score ss draw s v)

axiom law {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (G : Score b → ℝ) (mG : Measurable G) (c : ℝ) (cap : ∀ B, |G B|≤c) :
    (template C ss hd draw fit).average (fun s v => G (score ss draw (decodeSeed d ss.length s) v)) =
      ∫ B, G B ∂demand (predicateLaw hd draw) ss

axiom evaluated {b k d q : ℕ} (C : Coding b q) (ss : List ℝ) (hd : 0<d) (draw : Fin d → Program b k)
    (fit : ss.length*k≤C.arity) (w : Assignment b) (g : ℝ → ℝ) (mg : Measurable g)
    (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (template C ss hd draw fit).average (fun s v => g (score ss draw (decodeSeed d ss.length s) v w)) =
      Lax641446.TruthSlots.stack (predicateLaw hd draw) ss (fun B => g (B w)) 0

end
end Lax641446.DemandTemplate
