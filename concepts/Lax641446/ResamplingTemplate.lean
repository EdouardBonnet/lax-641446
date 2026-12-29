import Lax641446.ComparisonTemplates
import Lax641446.ScoreResampling

/-!
---
title: The local numerical form that resamples complete primary slots
type: construction
---
A uniform draw selects a refresh flag and two programs in each slot.
The first program always supplies the original score. A retained slot
reuses its program and its amplitude. A refreshed slot uses independently
drawn replacements for both. The mask and the two Boolean tables per
slot suffice to determine the numerical pattern.
-/
namespace Lax641446.ResamplingTemplate
open MeasureTheory Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.RoundedScores Lax641446.DemandTemplate
open Lax641446.ComparisonTemplates Lax641446.PrimaryScoreLaw Lax641446.FiniteWeights
open scoped Classical ENNReal
noncomputable section

abbrev Atom (h d : ℕ) := Fin h × Fin d × Fin d
abbrev Draw (h d n : ℕ) := Fin n → Atom h d
abbrev Pattern (k n : ℕ) := (Fin n → Bool) × (Bool → Lax641446.DemandTemplate.Pattern k n)

/-- One digit per slot, split into a flag and two public draws. -/
def decode (h d n : ℕ) : Fin (Fintype.card (Draw h d n)) ≃ Draw h d n :=
  let atom : Fin (h*(d*d)) ≃ Atom h d :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  (finCongr (by simp [Draw,Atom] : Fintype.card (Draw h d n) = (h*(d*d))^n)).trans
    (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) atom))

def keep {h d n : ℕ} (s : Draw h d n) (i : Fin n) : Bool := decide ((s i).1.val ≠ 0)
def chosen {h d n : ℕ} (s : Draw h d n) (side : Bool) (i : Fin n) : Fin d :=
  if side && !keep s i then (s i).2.2 else (s i).2.1

def amplitudes {n : ℕ} (m : Fin n → Bool) (side : Bool) (v : Fin (n+n) → ℝ) (i : Fin n) :=
  if side && !m i then v (Fin.natAdd n i) else v (i.castAdd n)

def pack {n : ℕ} (x : Fin n → ℝ × ℝ) : Fin (n+n) → ℝ :=
  Fin.append (fun i => (x i).1) (fun i => (x i).2)

def amplitudeLaw (n : ℕ) := Measure.pi (fun _ : Fin n => amplitude.prod amplitude)

def scheme {b k h d q : ℕ} (C : Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ) : Scheme b C.arity where
  seeds := Fintype.card (Draw h d ss.length)
  patterns := Fintype.card (Pattern k ss.length)
  dimension := ss.length+ss.length
  weight _ := 1/(Fintype.card (Draw h d ss.length):ℚ)
  positive _ := by positivity
  normalized := by
    have hn : (h:ℚ)≠0 := by positivity
    have dn : (d:ℚ)≠0 := by positivity
    simp [Draw,Atom,hn,dn]
  pattern i :=
    let s := (decode h d ss.length) i
    Fintype.equivFin (Pattern k ss.length) (keep s,fun side j => (draw (chosen s side j)).test)
  names i side := Lax641446.DemandTemplate.names draw (chosen ((decode h d ss.length) i) side)
  law _ := (W:ℝ≥0∞) • (amplitudeLaw ss.length).map pack
  finite _ := by
    have : IsProbabilityMeasure amplitude := ⟨amplitudeMass⟩
    have : IsProbabilityMeasure (amplitudeLaw ss.length) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin ss.length => amplitude.prod amplitude)))
    exact ⟨by simp only [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  entry t side v row := let p := (Fintype.equivFin (Pattern k ss.length)).symm t
                        numerical ss fit (p.2 side) (amplitudes p.1 side v) row
  measurable t side row := (numerical_m ss fit _ row).comp (measurable_pi_lambda _ fun i => by
    unfold amplitudes
    split <;> exact measurable_pi_apply _)

def endpoint {b k h d : ℕ} (ss : List ℝ) (draw : Fin d → Program b k) (s : Draw h d ss.length)
    (side : Bool) (v : Fin ss.length → ℝ × ℝ) : Score b :=
  Lax641446.DemandTemplate.score ss draw (chosen s side) (amplitudes (keep s) side (pack v))

axiom realized {b k h d q : ℕ} (C : Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ) (G : Score b → Score b → ℝ)
    (mg : Measurable (Function.uncurry G)) :
    (scheme C ss hh hd draw fit W).raw G =
      W*∑ s : Draw h d ss.length, (1/(Fintype.card (Draw h d ss.length):ℝ))*
        ∫ v, G (endpoint ss draw s false v) (endpoint ss draw s true v) ∂amplitudeLaw ss.length

axiom support {b k h d q : ℕ} (C : Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (room : radius ss≤C.radius) (W : ℕ) :
    (scheme C ss hh hd draw fit W).bounded C.radius ∧ (scheme C ss hh hd draw fit W).raw (fun _ _ => 1)=W

end
end Lax641446.ResamplingTemplate
