import Lax641446.RareConjunction
import Lax641446Proofs.PrefixInformation
import Lax641446Proofs.ConditionalTypes
import Mathlib.Analysis.SpecificLimits.Normed

namespace Lax641446Proofs.RareConjunction

open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.EntropyRounding Lax641446.EntropyClipping
open Lax641446.ConditionalComparisons Lax641446.PrefixShortening Lax641446.PrefixInformation
open Lax641446.ConditionalTypes Lax641446.RareConjunction
open Filter Topology
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.RareConjunction.uniform
---
The reciprocal midpoint, reciprocal square root, and inverse-square error
all tend to zero. Both geometric error terms vanish because the honest
probability is strictly less than 1. Only finite sums over the fixed types
and comparison endpoints remain.
-/
theorem uniform {s k : ℕ} (weight : Fin s → ℝ) (left right : Fin k → Fin s)
    (p w lower upper bound ζ : ℝ) (hp : 0 < p) (hp1 : p < 1) (hl : 0 < lower) (tol : 0 < ζ) :
    ∃ t₀ ≥ 4, ∀ t ≥ t₀, 0 < epsilon p lower t ∧ envelope weight left right p w lower upper bound t < ζ := by
  let L := Real.log (1/p)
  let u (t : ℕ) := 1/(t:ℝ)^2
  let rate (t : ℕ) := (upper/lower)*(1/Real.sqrt (t/2 : ℕ))+u t
  let loss (t : ℕ) := u t+rate t/w
  let ent (t : ℕ) := (L+Real.log (1+bound*(upper+1)))/(t/2 : ℕ) +
    ((2*L)*((t:ℝ)*p^t)+2*p^t)*((upper+1)/lower) +
    (u t+2*L/t)+(1+Real.log (1/w))*(rate t/w)
  let E (t : ℕ) := loss t + 2*ent t
  have mid : Tendsto (fun t : ℕ => ((t/2:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_atTop.mpr fun n => ⟨2*n,fun t ht => by omega⟩
  have invsqrt : Tendsto (fun t : ℕ => 1/Real.sqrt (t/2 : ℕ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp mid).const_div_atTop 1
  have U : Tendsto u atTop (𝓝 0) := tendsto_const_div_pow 1 2 (by decide)
  have rate0 : Tendsto rate atTop (𝓝 0) := by
    simpa only [rate,mul_zero,zero_add] using (invsqrt.const_mul (upper/lower)).add U
  have loss0 : Tendsto loss atTop (𝓝 0) := by
    simpa only [loss,zero_div,zero_add] using U.add (rate0.div_const w)
  have geo : Tendsto (fun t : ℕ => p^t) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp1
  have lin : Tendsto (fun t : ℕ => (t:ℝ)*p^t) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 ((abs_of_pos hp).symm ▸ hp1)
  have e0 : Tendsto ent atTop (𝓝 0) := by
    have a := mid.const_div_atTop (L+Real.log (1+bound*(upper+1)))
    have b := ((lin.const_mul (2*L)).add (geo.const_mul 2)).mul_const ((upper+1)/lower)
    have c := U.add ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (2*L))
    have d := (rate0.div_const w).const_mul (1+Real.log (1/w))
    simpa only [ent,mul_zero,zero_add,zero_mul,zero_div] using ((a.add b).add c).add d
  have E0 : Tendsto E atTop (𝓝 0) := by simpa only [E,mul_zero,zero_add] using loss0.add (e0.const_mul 2)
  have type0 (i : Fin s) : Tendsto (fun t => (E t+rate t)/((1/p)*weight i)) atTop (𝓝 0) := by
    simpa only [zero_add,zero_div] using (E0.add rate0).div_const ((1/p)*weight i)
  have ord0 (i : Fin k) : Tendsto (fun t => (E t/weight (left i)+E t/weight (right i)+u t)/(1/p)) atTop (𝓝 0) := by
    simpa only [zero_div,zero_add] using (((E0.div_const _).add (E0.div_const _)).add U).div_const (1/p)
  have limit : Tendsto (envelope weight left right p w lower upper bound) atTop (𝓝 0) := by
    change Tendsto (fun t => (∑ i, (E t+rate t)/((1/p)*weight i)) +
      ∑ i, (E t/weight (left i)+E t/weight (right i)+u t)/(1/p)) atTop (𝓝 0)
    simpa only [Finset.sum_const_zero,zero_add] using
      (tendsto_finsetSum Finset.univ fun i _ => type0 i).add (tendsto_finsetSum Finset.univ fun i _ => ord0 i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (limit.eventually_lt_const tol)
  refine ⟨max 4 N,le_max_left .., fun t ht => ⟨?_,hN t ((le_max_right ..).trans ht)⟩⟩
  have ht' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  exact lt_min (pow_pos hp _) (div_pos (mul_pos hl (pow_pos hp _)) (by positivity))

theorem budget_mono {s k : ℕ} (weight : Fin s → ℝ) (left right : Fin k → Fin s) (hw : ∀ i, 0 ≤ weight i)
    {A e e' r r' u u' : ℝ} (ha : 0 ≤ A) (he : e ≤ e') (hr : r ≤ r') (hu : u ≤ u') :
    budget weight left right A e r u ≤ budget weight left right A e' r' u' := by
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _
  · exact div_le_div_of_nonneg_right (add_le_add he hr) (mul_nonneg ha (hw i))
  · exact div_le_div_of_nonneg_right (add_le_add (add_le_add (div_le_div_of_nonneg_right he (hw _))
      (div_le_div_of_nonneg_right he (hw _))) hu) ha

theorem rate_bound {b : ℕ} (M : Tests b) {j n : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    typeRate M n ≤ (M.upper/M.lower)*(1/Real.sqrt j) + M.error/(M.lower*M.p) := by
  have jpos : (0:ℝ) < j := by exact_mod_cast hj
  have npos : (0:ℝ) < n := jpos.trans_le (by exact_mod_cast hn)
  have eq : Real.sqrt n / (n:ℝ) = 1/Real.sqrt n := by
    apply (div_eq_div_iff npos.ne' (Real.sqrt_pos.mpr npos).ne').mpr; rw [Real.mul_self_sqrt npos.le,one_mul]
  have half : Real.sqrt n/(2*(n:ℝ)) ≤ Real.sqrt n/n :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) npos (by linarith)
  unfold typeRate
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((half.trans_eq eq).trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr jpos) (Real.sqrt_le_sqrt (show (j:ℝ) ≤ (n:ℝ) by exact_mod_cast hn))))
    (div_nonneg M.upper_nonneg M.lower_pos.le)) le_rfl

/--
---
conclusion: Lax641446.RareConjunction.calibrated
---
Among the first half of the coordinates choose one carrying the average
prefix entropy. Its remaining suffix still has at least half the samples
for the type-frequency estimate. Apply the clipping bounds and threshold
the resulting profile to obtain a common valuation.
-/
theorem calibrated {b : ℕ} (M : Tests b) (D : Parameters M) (v : ℝ) (W : Response b) (h : M.accepts v W) :
    ∃ H : Response b, M.system.calibrated M.tolerance H := by
  let S := M.system
  let t := M.context+1
  let J := t/2
  let p := S.honest
  let q := M.p
  let L := Real.log (1/p)
  let A := 1/p
  let w := S.mix.weight D.anchor.top
  let u := M.error/(M.lower*q)
  let U := 1/(t:ℝ)^2
  let rate := (M.upper/M.lower)*(1/Real.sqrt J)+U
  let lowerZ := M.lower*q/(M.upper+1)
  have len4 : 4 ≤ t := D.length
  have pt : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have pJ : 0 < J := by dsimp [J]; omega
  have jle : J ≤ M.context+1 := Nat.div_le_self t 2
  have hq : 0 < q := pow_pos M.honest_pos _
  have qle : q ≤ 1 := pow_le_one₀ M.honest_pos.le D.honest_lt.le
  have hw : 0 < w := S.positive _
  have posDen : 0 < M.upper+1 := by linarith [M.upper_nonneg]
  have hlq : 0 < M.lower*q := mul_pos M.lower_pos hq
  have zpos : 0 < lowerZ := div_pos hlq posDen
  have hA : 0 < A := one_div_pos.mpr M.honest_pos
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ M.honest_pos).mpr (by simpa using D.honest_lt.le))
  have error : M.error ≤ q := D.error.trans (min_le_left ..)
  have en : M.error ≤ M.lower*q/(2*(t:ℝ)^2) := D.error.trans (min_le_right ..)
  have scheduled := (le_div_iff₀ (by positivity : 0 < 2*(t:ℝ)^2)).mp en
  have small : (t:ℝ)^2*M.error ≤ M.lower*q := by nlinarith [mul_nonneg (sq_nonneg (t:ℝ)) M.error_pos.le]
  have small' : (t:ℝ)*M.error < M.lower*q := by
    have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have ht2 : (t:ℝ) ≤ (t:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right ht1 pt.le]
    nlinarith [mul_le_mul_of_nonneg_right ht2 M.error_pos.le, mul_pos pt M.error_pos]
  have urate : u ≤ U := by
    apply (div_le_div_iff₀ hlq (sq_pos_of_pos pt)).mpr
    linarith only [small]
  have norm := (Lax641446.PrefixShortening.normalization M D.anchor v W h small').2.2
  have zbound : lowerZ ≤ M.iid W := by
    have den : M.upper+M.error ≤ M.upper+1 := by linarith [error.trans qle]
    exact (div_le_div_of_nonneg_left hlq.le (add_pos_of_nonneg_of_pos M.upper_nonneg M.error_pos) den).trans norm
  obtain ⟨j,m,hj,length,pos,ent⟩ := Lax641446.PrefixInformation.large_increment M D.anchor v W h
    D.honest_lt.le small error J pJ jle
  have fields : ∀ s, mean (conditioned (mixture S) W j m pos)
      (fun a => |S.mix.weight s * mean (S.law s) (density (mixture S) W m a) - S.mix.weight s*A*S.target s|) ≤ rate := by
    intro s; refine (Lax641446.ConditionalTypes.conditional_rate M v W h length pos s).trans ?_
    refine (rate_bound M pJ (show J ≤ m+1 by dsimp [J,t] at *; omega)).trans (add_le_add le_rfl urate)
  have logq : Real.log (1/(q^2)) = 2*(t:ℝ)*L := by
    dsimp [q,Tests.p,L,t,p,S]; simp [one_div,Real.log_inv,Real.log_pow]; ring
  have rare : q^2*(Real.log (1/(q^2))+2)/lowerZ =
      ((2*L)*((t:ℝ)*p^t)+2*p^t)*((M.upper+1)/M.lower) := by
    rw [logq]
    change q^2*(2*(t:ℝ)*L+2)/(M.lower*q/(M.upper+1)) = ((2*L)*((t:ℝ)*q)+2*q)*((M.upper+1)/M.lower)
    field_simp [M.lower_pos.ne',hq.ne']
  have regular : (1+Real.log (1/(q^2)))*u ≤ U+2*L/t := by
    rw [logq]
    calc
      _ ≤ (1+2*(t:ℝ)*L)*U := mul_le_mul_of_nonneg_left urate (by positivity)
      _ = _ := by dsimp [U]; field_simp
  let C : Window M := {
    anchor := D.anchor, j := j, m := m, length := length, honest_le := D.honest_lt.le
    beta := q^2, beta_pos := sq_pos_of_pos hq, beta_le := pow_le_one₀ hq.le qle
    lowerZ := lowerZ, lowerZ_pos := zpos, shortfall := prefixCost M/J, rate := rate
    small := by
      refine lt_of_le_of_lt ?_ D.slack
      apply budget_mono S.mix.weight S.left S.right S.mix.nonnegative hA.le _ le_rfl urate
      have mBound : stepLoss u rate w ≤ U+rate/w := add_le_add urate le_rfl
      have eBound : entropyLoss (prefixCost M/J) (q^2) lowerZ u (1/w) rate w ≤
          (L+Real.log (1+M.bound*(M.upper+1)))/J +
          ((2*L)*((t:ℝ)*p^t)+2*p^t)*((M.upper+1)/M.lower) +
          (U+2*L/t)+(1+Real.log (1/w))*(rate/w) := by
        unfold entropyLoss; rw [rare]
        exact add_le_add (add_le_add le_rfl regular) le_rfl
      linarith only [mBound,eBound]
  }
  have rates : Rates M C W := {
    normalizes := by change lowerZ ≤ normalizer (mixture S) W j m; rw [Lax641446Proofs.ConditionalComparisons.normalizer_eq M length]; exact zbound
    entropy := ent
    types := fields
  }
  obtain ⟨profile⟩ := Lax641446.EntropyClipping.profile M C v W h rates
  exact Lax641446.EntropyRounding.common _ _ profile

end
end Lax641446Proofs.RareConjunction
