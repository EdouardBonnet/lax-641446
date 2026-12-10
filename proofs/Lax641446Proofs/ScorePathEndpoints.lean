import Lax641446.ScorePathEndpoints
import Mathlib.Tactic

namespace Lax641446Proofs.ScorePathEndpoints
open MeasureTheory Lax641446.ScorePathEndpoints
noncomputable section
variable {Z A : Type} [MeasurableSpace Z] [MeasurableSpace A]

private theorem mean_positive (P : Measure Z) (f : Z → ℝ) (h : Integrable f P) :
    max (∫ z, f z ∂P) 0≤∫ z, max (f z) 0 ∂P :=
  max_le (integral_mono h h.pos_part (fun _ => le_max_left _ _)) (integral_nonneg fun _ => le_max_right _ _)

private theorem difference (P : Measure Z) (f g : Z → ℝ) (hf : Integrable f P) (hg : Integrable g P) :
    (∫ z, f z ∂P)-(∫ z, g z ∂P)≤loss P f g := by
  rw [←integral_sub hf hg]
  exact (le_max_left _ _).trans (mean_positive P _ (hf.sub hg))

/--
---
conclusion: Lax641446.ScorePathEndpoints.vertical
---
Moving the absolute value inside the background integral bounds the
conditional width by the vertical path distance.
-/
theorem vertical (P : Measure Z) (lo hi : Z → ℝ) :
    |width P lo hi| ≤ ∫ z, |hi z-lo z| ∂P := abs_integral_le_integral_abs

/--
---
conclusion: Lax641446.ScorePathEndpoints.ordered
---
Compare the two upper endpoints and the reversed lower endpoints in
the same background. The sum of the two one-sided path errors bounds
both the difference of the widths and zero.
-/
theorem ordered (P : Measure Z) (l h l' h' : Z → ℝ)
    (il : Integrable l P) (ih : Integrable h P) (il' : Integrable l' P) (ih' : Integrable h' P) :
    max (width P l h-width P l' h') 0≤loss P h h'+loss P l' l := by
  apply max_le
  · rw [width,width,integral_sub ih il,integral_sub ih' il']
    linarith [difference P h h' ih ih',difference P l' l il' il]
  · exact add_nonneg (integral_nonneg fun _ => le_max_right _ _) (integral_nonneg fun _ => le_max_right _ _)

/--
---
conclusion: Lax641446.ScorePathEndpoints.amplitude
---
For each amplitude compare its conditional value to both endpoints.
Averaging those inequalities over a fresh amplitude bounds the
opposite side of its centered response. The two signs of the response
give the same pair of path losses after integration.
-/
theorem amplitude (P : Measure Z) (Q : Measure A) [IsProbabilityMeasure Q] (lo hi : Z → ℝ) (H : A → Z → ℝ)
    (il : Integrable lo P) (iu : Integrable hi P) (iH : ∀ a, Integrable (H a) P)
    (average : Integrable (fun a => ∫ z, H a z ∂P) Q)
    (lowLoss : Integrable (fun a => loss P lo (H a)) Q)
    (highLoss : Integrable (fun a => loss P (H a) hi) Q) :
    (∫ a, max (|center P Q H a|-width P lo hi) 0 ∂Q) ≤
      2*((∫ a, loss P lo (H a) ∂Q)+(∫ a, loss P (H a) hi ∂Q)) := by
  let h (a : A) := ∫ z, H a z ∂P
  let m := ∫ a, h a ∂Q
  let l := ∫ z, lo z ∂P
  let u := ∫ z, hi z ∂P
  let dl (a : A) := loss P lo (H a)
  let du (a : A) := loss P (H a) hi
  let L := ∫ a, dl a ∂Q
  let U := ∫ a, du a ∂Q
  have low (a : A) : l-h a≤dl a := difference P _ _ il (iH a)
  have high (a : A) : h a-u≤du a := difference P _ _ (iH a) iu
  have low0 (a : A) : 0≤dl a := integral_nonneg fun _ => le_max_right _ _
  have high0 (a : A) : 0≤du a := integral_nonneg fun _ => le_max_right _ _
  have L0 : 0≤L := integral_nonneg low0
  have U0 : 0≤U := integral_nonneg high0
  have ih : Integrable h Q := average
  have idl : Integrable dl Q := lowLoss
  have idu : Integrable du Q := highLoss
  have hl : l-m≤L := calc
    l-m = ∫ a, l-h a ∂Q := by rw [integral_sub (integrable_const l) ih,integral_const,probReal_univ,one_smul]
    _ ≤ L := integral_mono ((integrable_const l).sub ih) idl low
  have hu : m-u≤U := calc
    m-u = ∫ a, h a-u ∂Q := by rw [integral_sub ih (integrable_const u),integral_const,probReal_univ,one_smul]
    _ ≤ U := integral_mono (ih.sub (integrable_const u)) idu high
  have point (a : A) : max (|h a-m|-(u-l)) 0≤dl a+du a+(L+U) := by
    apply max_le _ (by linarith [low0 a,high0 a])
    rcases le_total 0 (h a-m) with hp|hn
    · rw [abs_of_nonneg hp]; linarith [high a,low0 a]
    · rw [abs_of_nonpos hn]; linarith [low a,high0 a]
  change (∫ a, max (|h a-m|-width P lo hi) 0 ∂Q)≤2*(L+U)
  rw [width,integral_sub iu il]
  have result := integral_mono (((average.sub (integrable_const m)).abs.sub (integrable_const (u-l))).pos_part)
    ((lowLoss.add highLoss).add (integrable_const (L+U))) point
  calc
    _ ≤ ∫ a, (dl a+du a)+(L+U) ∂Q := result
    _ = 2*(L+U) := by
      have isum : Integrable (fun a => dl a+du a) Q := idl.add idu
      rw [integral_add isum (integrable_const (L+U)),integral_add idl idu,
        integral_const,probReal_univ,one_smul]
      change (L+U)+(L+U)=_; ring

end
end Lax641446Proofs.ScorePathEndpoints
