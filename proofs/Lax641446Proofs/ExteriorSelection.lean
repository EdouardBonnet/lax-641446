import Lax641446.ExteriorSelection
import Mathlib.Tactic

namespace Lax641446Proofs.ExteriorSelection

open Lax641446.ExteriorSelection Lax641446.RoundedScores MeasureTheory

noncomputable section
open scoped Classical

/--
---
conclusion: Lax641446.ExteriorSelection.select
---
A discarded exterior has error exceeding ε times its scale. Its iid bound charges
all its success to that error. If every retained exterior failed the lower success
bound, integrating would fall short of the signal by a positive multiple of the variance.
-/
theorem select {b : ℕ} (M : Tests b) (T ν : ℝ) (hT : 0 ≤ T) (hν : 0 < ν)
    {Ω : Type} [MeasurableSpace Ω] (D : Exterior M T ν Ω) :
    ∃ x, M.accepts (D.v x) (D.W x) := by
  have ppos : 0 < M.p := pow_pos M.honest_pos _
  have a : 0 ≤ M.upper*M.p := mul_nonneg M.upper_nonneg ppos.le
  have c : 0 ≤ M.upper*M.p/M.error := div_nonneg a M.error_pos.le
  have cv := mul_pos M.lower_pos ppos
  have K : 0 < M.lower*M.p*((T+1)*ν) :=
    mul_pos cv (mul_pos (by linarith) hν)
  by_contra! bad
  have point (x : Ω) :
      (if D.v x ≤ M.bound then M.iid (D.W x) else 0) ≤
        (M.lower*M.p)*D.v x + (M.upper*M.p/M.error+1)*D.error x := by
    have err := D.error_nonneg x
    have scale := D.v_nonneg x
    have first := mul_nonneg cv.le scale
    have second := mul_nonneg (by linarith : 0 ≤ M.upper*M.p/M.error+1) err
    split_ifs with bounded
    · by_cases keep : D.error x ≤ M.error*D.v x
      · by_cases pos : 0 < D.v x
        · have low : M.iid (D.W x) < M.lower*D.v x*M.p := by
            by_contra! large
            apply bad x
            refine ⟨pos,bounded,large,?_,?_⟩
            · intro s
              linarith only [D.pattern_upper x s,keep]
            · exact fun j s => (D.order_upper x j s).trans keep
          nlinarith only [low,second]
        · have zero : D.v x = 0 := le_antisymm (le_of_not_gt pos) scale
          have h := D.iid_upper x
          rw [zero,mul_zero] at keep h ⊢
          linarith
      · have h := mul_le_mul_of_nonneg_left (le_of_not_ge keep) c
        have cancel : (M.upper*M.p/M.error)*(M.error*D.v x) = M.upper*M.p*D.v x := by
          field_simp [M.error_pos.ne']
        rw [cancel] at h
        linarith only [D.iid_upper x,h,first]
    · linarith
  have limit := integral_mono D.signal_integrable
    ((D.v_integrable.const_mul _).add (D.error_integrable.const_mul _)) (fun x => (D.signal_le x).trans (point x))
  simp only [Pi.add_apply] at limit
  rw [integral_add (D.v_integrable.const_mul _) (D.error_integrable.const_mul _),
    integral_const_mul,integral_const_mul] at limit
  have mean := mul_le_mul_of_nonneg_left D.v_mean cv.le
  linarith only [K,D.signal,limit,mean,D.error_mean]


end
end Lax641446Proofs.ExteriorSelection
