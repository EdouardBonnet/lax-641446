import Lax641446.ScoreCells
import Lax641446Proofs.CellSmoothing

namespace Lax641446Proofs.ScoreCells
open MeasureTheory Lax641446.ScoreKeys Lax641446.CellSmoothing Lax641446.RoundedScores
open Lax641446.FiniteWeights Lax641446.ExteriorSelection Lax641446.ScoreCells
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.ScoreCells.refinement
---
A refined label is the binary string of the old answers followed by
three padded lists per slot. Restricting the label to its prefix gives
the old cell. Restricting it to one indexed block gives exactly the
answers of the original presentation at that assignment.
-/
theorem refinement {b a k s : ℕ} (old : Names b a) (x : Fin s → Record b k) (w : Assignment b) :
    parent a s k (cell (refine old x) w) = cell old w ∧
    ∀ i t, answers (cell (refine old x) w) i t = restrictBits (entry (x i) t).names w := by
  constructor
  · apply (number a).injective.eq_iff.mpr
    funext i
    simp [cell,restrictBits,refine]
  · intro i t
    funext q
    simp only [answers,cell,Equiv.symm_apply_apply,restrictBits,refine,Fin.addCases_right,address]

/--
---
conclusion: Lax641446.ScoreCells.slot
---
The primary predicate and both path endpoints read only their designated
question lists. The descriptor reads only the parent prefix. Evaluating
all these functions on a refined label reproduces their values on every
assignment in that cell, for every interpolation time and amplitude.
-/
theorem slot {b l k s : ℕ} (M : Tests b) (old : Names b l) (x : Fin s → Record b k)
    (i : Fin s) (mode : Lax641446.ScorePathMenu.Mode M) (τ : Fin (2^l) → Bool)
    (a t : ℝ) (w : Assignment b) :
    let z := cell (refine old x) w
    (x i).primary.eval w = (x i).primary.test (answers z i 0) ∧
    Lax641446.ScorePathMenu.endpoints M mode (τ (cell old w)) (samples (x i) a t) w =
      Lax641446.ScorePathMenu.endpoints M mode (τ (parent l s k z)) (cellSamples x i z a t) (fun _ => false) ∧
    Lax641446.ScorePathMenu.path M mode (τ (cell old w)) (samples (x i) a t) w =
      Lax641446.ScorePathMenu.path M mode (τ (parent l s k z)) (cellSamples x i z a t) (fun _ => false) := by
  dsimp only
  obtain ⟨hp,ha⟩ := Lax641446.ScoreCells.refinement old x w
  have eq (j : Fin 3) := ha i j
  constructor
  · rw [eq]
    rfl
  · rw [hp]
    have en : Lax641446.ScorePathMenu.endpoints M mode (τ (cell old w)) (samples (x i) a t) w =
        Lax641446.ScorePathMenu.endpoints M mode (τ (cell old w)) (cellSamples x i (cell (refine old x) w) a t) (fun _ => false) := by
      unfold Lax641446.ScorePathMenu.endpoints
      simp only [samples,cellSamples,Program.eval,eq]
    exact ⟨en,congrArg (fun v : ℝ × ℝ => (1-t)*v.1+t*v.2) en⟩

private theorem lm {b k : ℕ} (names : Names b k) (B : Score b) (H : Score b → Bool) (mh : Measurable H) :
    Measurable (lookup names B H) := by
  have h : Measurable (liftShift names B) :=
    measurable_pi_lambda _ fun w => measurable_const.add (measurable_pi_apply (cell names w))
  exact (measurable_of_finite indicator).comp (mh.comp h)

private theorem cap {b k : ℕ} (names : Names b k) (B : Score b) (H : Score b → Bool)
    (v : Vec (2^k)) : |lookup names B H v| ≤ 1 := by
  unfold lookup
  cases H (liftShift names B v) <;> norm_num [indicator]

private theorem translate {b k : ℕ} (ξ : ℝ) (names : Names b k) (B : Score b) (H : Score b → Bool)
    (u v : Vec (2^k)) :
    smoothed ξ (lookup names (liftShift names B u) H) v = smoothed ξ (lookup names B H) (u+v) := by
  apply integral_congr_ae
  filter_upwards with y
  unfold lookup
  congr 2
  funext w
  simp [liftShift,add_assoc]

private theorem shifted_gradient {b k : ℕ} (ξ : ℝ) (pos : 0 < ξ) (names : Names b k) (B : Score b)
    (H : Score b → Bool) (mh : Measurable H) (u : Vec (2^k)) (i : Fin (2^k)) :
    component ξ names (liftShift names B u) H i = gradient ξ (lookup names B H) u i := by
  let d : Vec (2^k) := Pi.single i 1
  have l := Lax641446.CellSmoothing.path ξ pos _ (lm names (liftShift names B u) H mh) 1
    (cap names (liftShift names B u) H) 0 d 0
  have r := Lax641446.CellSmoothing.path ξ pos _ (lm names B H mh) 1 (cap names B H) u d 0
  have eq (t : ℝ) := translate ξ names B H u (t • d)
  simp only [zero_add,funext eq] at l
  simpa [component,d,Pi.single_apply,ite_mul,Finset.sum_ite_eq'] using l.unique r

/--
---
conclusion: Lax641446.ScoreCells.derivative
---
Adding a cellwise velocity to the score translates the finite vector
of cell shifts by that velocity. The derivative of the probability of
the lookup is the sum of its current cell gradients times the velocities.
-/
theorem derivative {b k : ℕ} (ξ : ℝ) (pos : 0 < ξ) (names : Names b k) (B : Score b) (H : Score b → Bool)
    (mh : Measurable H) (v : Vec (2^k)) (t : ℝ) :
    HasDerivAt (fun r : ℝ => value ξ names (liftShift names B (r • v)) H)
      (∑ z, v z * component ξ names (liftShift names B (t • v)) H z) t := by
  have eq (r : ℝ) : value ξ names (liftShift names B (r • v)) H = smoothed ξ (lookup names B H) (r • v) := by
    simpa [value] using translate ξ names B H (r • v) 0
  simp only [funext eq,shifted_gradient ξ pos names B H mh]
  simpa using Lax641446.CellSmoothing.path ξ pos _ (lm names B H mh) 1 (cap names B H) 0 v t

/--
---
conclusion: Lax641446.ScoreCells.empty
---
Changing a coordinate indexed by an empty cell leaves every value of
the score fixed, so the corresponding one-dimensional lookup is constant.
Its derivative is zero.
-/
theorem empty {b k : ℕ} (ξ : ℝ) (pos : 0 < ξ) (names : Names b k) (B : Score b) (H : Score b → Bool)
    (mh : Measurable H) (z : Fin (2^k)) (vacant : ∀ w, cell names w ≠ z) :
    component ξ names B H z = 0 := by
  let v : Vec (2^k) := Pi.single z 1
  have eq (r : ℝ) : liftShift names B (r • v) = B := by
    funext w
    simp [liftShift,v,vacant]
  have h := Lax641446.ScoreCells.derivative ξ pos names B H mh v 0
  simp only [eq] at h
  simpa [v,Pi.single_apply,ite_mul,Finset.sum_ite_eq'] using h.unique (hasDerivAt_const (0:ℝ) (value ξ names B H))

end
end Lax641446Proofs.ScoreCells
