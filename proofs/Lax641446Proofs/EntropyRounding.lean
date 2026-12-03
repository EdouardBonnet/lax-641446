import Lax641446.EntropyRounding
import Mathlib.Tactic

namespace Lax641446Proofs.EntropyRounding

open Lax641446.EntropyRounding Lax641446.ExteriorSelection Lax641446.FiniteWeights
noncomputable section
open scoped Classical

/--
---
conclusion: Lax641446.EntropyRounding.threshold_error
---
Rounding $x$ to the nearer endpoint costs at most its distance to $y$ plus the
distance from $y$ to its nearer endpoint. The tangent-line inequality for the
logarithm gives $1-y/A≤\log(A/y)$ for $y>0$, which bounds both endpoint distances
on the respective halves of the interval.
-/
theorem threshold_error {A x y : ℝ} (hA : 0 < A) (hy : 0 ≤ y) (hxy : y ≤ x) (hyA : y ≤ A) :
    |x-A*indicator (boolean A x)| ≤ x-y+2*defect A y := by
  have hx := hy.trans hxy
  have two (z : ℝ) (s : Bool) : |z-A*indicator (boolean A z)| ≤ |z-A*indicator s| := by
    cases s <;> by_cases h : A/2 < z <;> simp [boolean,indicator,h] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self z,neg_le_abs z,le_abs_self (z-A),neg_le_abs (z-A)]
  have endpoint : |y-A*indicator (boolean A y)| ≤ 2*defect A y := by
    rcases eq_or_lt_of_le hy with h | pos
    · subst y; simp [boolean,indicator,defect,show ¬ A/2 < 0 by linarith]
    have log := Real.log_le_sub_one_of_pos (div_pos pos hA)
    have key : 1-y/A ≤ Real.log (A/y) := by
      rw [Real.log_div pos.ne' hA.ne'] at log
      rw [Real.log_div hA.ne' pos.ne']; linarith
    have mul := mul_le_mul_of_nonneg_left key (by linarith : (0:ℝ) ≤ 2*y)
    have eq : A*(1-y/A) = A-y := by field_simp
    have nonneg : 0 ≤ 1-y/A := sub_nonneg.mpr ((div_le_one hA).mpr hyA)
    by_cases high : A/2 < y
    · simp only [boolean,high,decide_true,indicator,if_true,mul_one,defect,abs_of_nonpos (sub_nonpos.mpr hyA)]
      nlinarith only [mul,eq,mul_nonneg (by linarith : 0 ≤ 2*y-A) nonneg]
    · have lo : y/A ≤ 1/2 := (div_le_iff₀ hA).mpr (by linarith)
      simp [boolean,indicator,high,defect,abs_of_nonneg hy]
      nlinarith only [mul,mul_nonneg hy (by linarith : 0 ≤ 1/2-y/A)]
  have tri := abs_sub_le x y (A*indicator (boolean A y))
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at tri
  exact (two x (boolean A y)).trans (tri.trans (add_le_add_right endpoint _))

private theorem mono {α : Type} [Fintype α] (P : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    mean P f ≤ mean P g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonnegative i))

private theorem add {α : Type} [Fintype α] (P : Law α) (f g : α → ℝ) :
    mean P (fun x => f x+g x) = mean P f+mean P g := by simp [mean,mul_add,Finset.sum_add_distrib]

private theorem mul {α : Type} [Fintype α] (P : Law α) (a : ℝ) (f : α → ℝ) :
    mean P (fun x => a*f x) = a*mean P f := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem const {α : Type} [Fintype α] (P : Law α) (a : ℝ) : mean P (fun _ => a) = a := by
  simp [mean,← Finset.sum_mul,P.total]

private theorem sums {α β : Type} [Fintype α] [Fintype β] (P : Law α) (f : β → α → ℝ) :
    mean P (fun a => ∑ b, f b a) = ∑ b, mean P (f b) := by
  unfold mean; simp only [Finset.mul_sum]; exact Finset.sum_comm

private theorem abs_diff {α : Type} [Fintype α] (P : Law α) (f g : α → ℝ) :
    |mean P f-mean P g| ≤ mean P (fun x => |f x-g x|) := by
  unfold mean; rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl
    (fun i _ => by rw [abs_mul,abs_of_nonneg (P.nonnegative i)]))

private theorem fst_marginal {b : ℕ} (S : Primitive b) (j : Fin S.orders) (f : Predicate b → ℝ) :
    mean (S.pair j) (fun v => f v.1) = mean (S.law (S.left j)) f := by
  simp only [mean,Fintype.sum_prod_type,← Finset.sum_mul,S.fst_law]

private theorem snd_marginal {b : ℕ} (S : Primitive b) (j : Fin S.orders) (f : Predicate b → ℝ) :
    mean (S.pair j) (fun v => f v.2) = mean (S.law (S.right j)) f := by
  unfold mean; rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [← Finset.sum_mul,S.snd_law]

private theorem order_point (A x y : ℝ) (a b : Bool) :
    A*indicator (a && !b) ≤ |x-A*indicator a| + max (x-y) 0 + |y-A*indicator b| := by
  cases a <;> cases b <;> simp [indicator] <;>
    linarith [abs_nonneg x,abs_nonneg y,abs_nonneg (x-A),abs_nonneg (y-A),
      neg_le_abs (x-A),le_abs_self y,le_max_left (x-y) 0,le_max_right (x-y) 0]

/--
---
conclusion: Lax641446.EntropyRounding.common
---
Sum the clipping and entropy errors under the mixture and bound each type by
dividing by its positive mixture weight. Use the 2 marginals of each ordered
comparison. The expected sum of all the errors is below the tolerance, so one
positive-mass prefix satisfies every calibration and comparison.
-/
theorem common {b : ℕ} (S : Primitive b) (ζ : ℝ) (P : Profile S ζ) :
    ∃ H : Response b, S.calibrated ζ H := by
  let H (d : Fin P.prefixes) (r : Predicate b) := boolean P.A (P.density d r)
  let distance (d : Fin P.prefixes) (r : Predicate b) := |P.density d r-P.A*indicator (H d r)|
  let err (s : Fin S.types) (d : Fin P.prefixes) := mean (S.law s) (distance d)
  let ρ := P.loss+2*P.entropy
  have mixBound : mean P.prefixLaw (fun d => mean S.mix (fun s => err s d)) ≤ ρ := by
    have bound := mono P.prefixLaw fun d => mono S.mix fun s => mono (S.law s) fun r =>
      Lax641446.EntropyRounding.threshold_error P.positive (P.range d r).1 (P.range d r).2.1 (P.range d r).2.2
    simp only [add,mul] at bound
    change mean P.prefixLaw (fun d => mean S.mix (fun s => err s d)) ≤ _
    exact bound.trans (add_le_add P.clipping_loss (mul_le_mul_of_nonneg_left P.entropy_defect (by norm_num)))
  have errBound (s : Fin S.types) : mean P.prefixLaw (err s) ≤ ρ/S.mix.weight s := by
    apply (le_div_iff₀ (S.positive s)).mpr
    rw [mul_comm,← mul]
    apply (mono P.prefixLaw ?_).trans mixBound
    intro d
    have nonneg (i : Fin S.types) : 0 ≤ err i d := Finset.sum_nonneg
      (s:=Finset.univ) (f:=fun r => (S.law i).weight r*distance d r)
      (fun r _ => mul_nonneg ((S.law i).nonnegative r) (abs_nonneg _))
    exact Finset.single_le_sum (s:=Finset.univ) (f:=fun i => S.mix.weight i*err i d)
      (fun i _ => mul_nonneg (S.mix.nonnegative i) (nonneg i)) (Finset.mem_univ s)
  let calib (s : Fin S.types) (d : Fin P.prefixes) := |mass (S.law s).weight (H d)-S.target s|
  let order (j : Fin S.orders) (d : Fin P.prefixes) :=
    mean (S.pair j) (fun v => indicator (H d v.1 && !(H d v.2)))
  have calBound (s : Fin S.types) : mean P.prefixLaw (calib s) ≤ (ρ+P.rate)/(P.A*S.mix.weight s) := by
    have per (d : Fin P.prefixes) : (S.mix.weight s*P.A)*calib s d ≤
        S.mix.weight s*err s d + |S.mix.weight s*mean (S.law s) (P.density d)-S.mix.weight s*P.A*S.target s| := by
      let w := S.mix.weight s
      let m := mass (S.law s).weight (H d)
      let z := mean (S.law s) (P.density d)
      have tr := abs_sub_le (w*P.A*m) (w*z) (w*P.A*S.target s)
      have diff := abs_diff (S.law s) (P.density d) (fun r => P.A*indicator (H d r))
      rw [mul] at diff
      change |z-P.A*m| ≤ err s d at diff
      have eq : |w*P.A*m-w*z| = w*|z-P.A*m| := by
        rw [show w*P.A*m-w*z = w*(P.A*m-z) by ring,abs_mul,
          abs_of_nonneg (show 0 ≤ w from S.mix.nonnegative s),abs_sub_comm (P.A*m) z]
      rw [eq,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (S.mix.nonnegative s) P.positive.le)] at tr
      exact tr.trans (add_le_add (mul_le_mul_of_nonneg_left diff (S.mix.nonnegative s)) le_rfl)
    have v := mono P.prefixLaw per
    simp only [mul,add] at v
    have u := (le_div_iff₀ (S.positive s)).mp (errBound s)
    apply (le_div_iff₀ (mul_pos P.positive (S.positive s))).mpr
    linarith only [v,u,P.types s]
  have ordBound (j : Fin S.orders) : mean P.prefixLaw (order j) ≤
      (ρ/S.mix.weight (S.left j)+ρ/S.mix.weight (S.right j)+P.order)/P.A := by
    have per (d : Fin P.prefixes) : P.A*order j d ≤ err (S.left j) d +
        mean (S.pair j) (fun v => max (P.density d v.1-P.density d v.2) 0) + err (S.right j) d := by
      have le := mono (S.pair j) (fun v => order_point P.A (P.density d v.1) (P.density d v.2)
        (H d v.1) (H d v.2))
      rw [mul,add,add] at le
      change _ ≤ mean (S.pair j) (fun v => distance d v.1) + _ + mean (S.pair j) (fun v => distance d v.2) at le
      rw [fst_marginal,snd_marginal] at le
      exact le
    have bound := mono P.prefixLaw per
    simp only [mul,add] at bound
    apply (le_div_iff₀ P.positive).mpr
    linarith only [bound,errBound (S.left j),errBound (S.right j),P.comparisons j]
  let E (d : Fin P.prefixes) := (∑ s, calib s d)+∑ j, order j d
  have small : mean P.prefixLaw E < ζ := by
    unfold E; rw [add,sums,sums]; exact (add_le_add (Finset.sum_le_sum (fun s _ => calBound s))
      (Finset.sum_le_sum (fun j _ => ordBound j))).trans_lt P.small
  have existsGood : ∃ d, 0 < P.prefixLaw.weight d ∧ E d < ζ := by
    by_contra! h
    have low : mean P.prefixLaw (fun _ => ζ) ≤ mean P.prefixLaw E := by
      apply Finset.sum_le_sum
      intro d _
      rcases eq_or_lt_of_le (P.prefixLaw.nonnegative d) with same | pos
      · simp [← same]
      · exact mul_le_mul_of_nonneg_left (h d pos) pos.le
    rw [const] at low; linarith
  obtain ⟨d,_,good⟩ := existsGood
  have cpos (s : Fin S.types) : 0 ≤ calib s d := abs_nonneg _
  have bit (x : Bool) : 0 ≤ indicator x := by cases x <;> norm_num [indicator]
  have opos (j : Fin S.orders) : 0 ≤ order j d := Finset.sum_nonneg
    (s:=Finset.univ) (f:=fun v => (S.pair j).weight v*indicator (H d v.1 && !(H d v.2)))
    (fun v _ => mul_nonneg ((S.pair j).nonnegative v) (bit _))
  change (∑ s, calib s d)+(∑ j, order j d) < ζ at good
  refine ⟨H d,fun s => ?_,fun j => ?_⟩
  · change calib s d < ζ
    linarith only [Finset.single_le_sum (fun i _ => cpos i) (Finset.mem_univ s),
      Finset.sum_nonneg (s:=Finset.univ) (fun i _ => opos i),good]
  · change order j d < ζ
    linarith only [Finset.single_le_sum (fun i _ => opos i) (Finset.mem_univ j),
      Finset.sum_nonneg (s:=Finset.univ) (fun i _ => cpos i),good]

end
end Lax641446Proofs.EntropyRounding
