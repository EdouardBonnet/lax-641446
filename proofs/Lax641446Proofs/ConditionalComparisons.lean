import Lax641446.ConditionalComparisons
import Lax641446Proofs.PrefixLaws

namespace Lax641446Proofs.ConditionalComparisons

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446.PrefixLaws
open Lax641446.ConditionalComparisons Lax641446Proofs.PrefixLaws
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

theorem mean_mixture {b : ℕ} (S : Primitive b) (f : Predicate b → ℝ) :
    mean (mixture S) f = mean S.mix (fun i => mean (S.law i) f) := by
  simp only [mean,mixture,Primitive.mixture,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => mul_assoc ..

theorem sampled_mixture {n : ℕ} (I : Fin n → Law α) (L : α → Law β) (f : (Fin n → β) → ℝ) :
    (∑ r, (∏ i, (∑ s, (I i).weight s*(L s).weight (r i)))*f r) =
      mean (sampled I) (fun s => mean (sampled (fun i => L (s i))) f) := by
  simp only [Fintype.prod_sum,Finset.sum_mul,mean,sampled,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by rw [Finset.prod_mul_distrib,mul_assoc]

theorem prior_split {b : ℕ} (P : Law (Predicate b)) (j m : ℕ) (f : Predicate b → ℝ) :
    mean (productLaw P j) (fun a => mean (productLaw P m) (fun d => f (meet a d))) =
      mean (productLaw P (j+m)) f := by
  simp_rw [Lax641446.PrefixLaws.law_iterate]
  rw [prior_mean,prior_mean,iterate_add]

theorem normalizer_eq {b j m : ℕ} (M : Tests b) (length : j+m=M.context) (W : Response b) :
    normalizer (mixture M.system) W j m = M.iid W := by
  let P := mixture M.system
  have h := prior_mean P (M.context+1) (fun r => indicator (W r))
  rw [productLaw,mean_map] at h
  change mean (productLaw P j) (success P W (m+1)) =
    mean (sampled (fun _ : Fin (M.context+1) => P)) (fun r => indicator (W (conjunction r)))
  rw [h,prior_mean,← length,Nat.add_assoc,iterate_add]; rfl

theorem normalization_positive {b j m : ℕ} (M : Tests b) (length : j+m=M.context)
    {v : ℝ} {W : Response b} (h : M.accepts v W) : 0 < normalizer (mixture M.system) W j m := by
  rw [normalizer_eq M length]
  exact lt_of_lt_of_le (mul_pos (mul_pos M.lower_pos h.1) (pow_pos M.honest_pos _)) h.2.2.1

theorem mixed_violation {b : ℕ} (M : Tests b) {v : ℝ} {W : Response b} (h : M.accepts v W)
    (k : Fin M.system.orders) :
    mean (M.system.pair k) (fun e => mean (productLaw (mixture M.system) M.context)
      (fun a => indicator (W (meet a e.1) && !(W (meet a e.2))))) ≤ M.error*v := by
  let S := M.system
  let I := sampled (fun _ : Fin M.context => S.mix)
  have avg : mean I (fun s => M.violation k s W) ≤ M.error*v := by
    simpa only [mean_const] using mean_mono I (h.2.2.2.2 k)
  calc
    _ = mean (S.pair k) (fun e => mean I (fun s => mean (sampled (fun i => S.law (s i)))
        (fun r => indicator (W (meet (conjunction r) e.1) && !(W (meet (conjunction r) e.2)))))) := by
      apply mean_congr; intro e _
      rw [productLaw,mean_map]
      exact sampled_mixture (fun _ : Fin M.context => S.mix) S.law _
    _ = _ := mean_swap _ _ _
    _ ≤ _ := by simpa only [Tests.violation,mean,sampled,conjunction_cons,meet_comm (conjunction _)] using avg

theorem posdiff_success {b : ℕ} (P : Law (Predicate b)) (W : Response b) (m : ℕ)
    (a : Predicate b) (e : Predicate b × Predicate b) :
    max (success P W m (meet a e.1)-success P W m (meet a e.2)) 0 ≤
      mean (productLaw P m) (fun d => indicator (W (meet (meet a d) e.1) && !(W (meet (meet a d) e.2)))) := by
  unfold success
  rw [← Lax641446.PrefixLaws.law_iterate,← Lax641446.PrefixLaws.law_iterate,← mean_sub]
  apply max_le
  · apply mean_mono; intro d
    rw [meet_swap a e.1 d,meet_swap a e.2 d]
    cases W (meet (meet a d) e.1) <;> cases W (meet (meet a d) e.2) <;> norm_num [indicator]
  · apply mean_nonneg; intro d; cases W _ && !(W _) <;> norm_num [indicator]

set_option maxHeartbeats 1000000 in
/--
---
conclusion: Lax641446.ConditionalComparisons.comparison_bound
---
On each prefix of positive likelihood the posterior weight cancels the density
denominator. Couple the 2 remaining conjunctions with the same suffix and
average the lifted-order hypothesis over all independent context types.
-/
theorem comparison_bound {b j m : ℕ} (M : Tests b) (length : j+m = M.context)
    (v : ℝ) (W : Response b) (accepts : M.accepts v W)
    (positive : 0 < normalizer (mixture M.system) W j m) (k : Fin M.system.orders) :
    let P := mixture M.system
    mean (conditioned P W j m positive) (fun a => mean (M.system.pair k)
      (fun e => max (density P W m a e.1-density P W m a e.2) 0)) ≤ M.error/(M.lower*M.p) := by
  let P := mixture M.system
  let Z := normalizer P W j m
  let z := success P W (m+1)
  let loss (a : Predicate b) (e : Predicate b × Predicate b) :=
    indicator (W (meet a e.1) && !(W (meet a e.2)))
  let G (a : Predicate b) := mean (M.system.pair k)
      (fun e => max (density P W m a e.1-density P W m a e.2) 0)
  change mean (conditioned P W j m positive) G ≤ _
  have cancel : mean (conditioned P W j m positive) G = mean (productLaw P j) (fun a => z a*G a)/Z :=
    mean_posterior (productLaw P j) z (success_nonnegative P W (m+1)) positive G
  rw [cancel]
  have raw : mean (productLaw P j) (fun a => z a * mean (M.system.pair k)
      (fun e => max (density P W m a e.1-density P W m a e.2) 0)) ≤ M.error*v := by
    calc
      _ ≤ mean (productLaw P j) (fun a => mean (M.system.pair k) (fun e =>
            mean (productLaw P m) (fun d => loss (meet a d) e))) := by
        apply mean_mono; intro a
        rw [← mean_scale]; apply mean_mono; intro e
        rcases eq_or_lt_of_le (success_range P W (m+1) a).1 with eq|pos
        · have hz : z a = 0 := eq.symm
          rw [hz,zero_mul]; apply mean_nonneg; intro d; unfold loss
          cases W _ && !(W _) <;> norm_num [indicator]
        · have hc : z a * max (density P W m a e.1-density P W m a e.2) 0 =
                max (success P W m (meet a e.1)-success P W m (meet a e.2)) 0 := by
            dsimp [density,z]
            rw [← sub_div]
            have hm := max_div_div_right pos.le (success P W m (meet a e.1)-success P W m (meet a e.2)) 0
            rw [zero_div] at hm
            rw [hm,mul_div_cancel₀ _ pos.ne']
          rw [hc]; exact posdiff_success P W m a e
      _ = mean (M.system.pair k) (fun e => mean (productLaw P (j+m)) (fun a => loss a e)) := by
        rw [mean_swap (productLaw P j) (M.system.pair k)]; apply mean_congr
        intro e _; exact prior_split P j m (fun a => loss a e)
      _ ≤ _ := by rw [length]; exact mixed_violation M accepts k
  have hp : 0 < M.lower*M.p := mul_pos M.lower_pos (pow_pos M.honest_pos _)
  have hZ : M.lower*v*M.p ≤ Z := by simpa only [Z,P,normalizer_eq M length] using accepts.2.2.1
  apply (div_le_div_iff₀ positive hp).mpr
  calc
    _ ≤ (M.error*v)*(M.lower*M.p) := mul_le_mul_of_nonneg_right raw hp.le
    _ = M.error*(M.lower*v*M.p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ M.error_pos.le

theorem mean_certain (a : α) (f : α → ℝ) : mean (certain a) f = f a := by
  simp [mean,certain,ite_mul]

theorem mean_first {b : ℕ} (S : Primitive b) (k : Fin S.orders) (f : Predicate b → ℝ) :
    mean (S.pair k) (fun e => f e.1) = mean (S.law (S.left k)) f := by
  simp only [mean,Fintype.sum_prod_type,← Finset.sum_mul,S.fst_law]

theorem top_endpoint {b : ℕ} {S : Primitive b} (top : Anchor S) (k : Fin S.orders)
    (hk : S.right k = top.top) (e : Predicate b × Predicate b) (he : 0 < (S.pair k).weight e) :
    e.2 = unitPred := by
  obtain ⟨r,s⟩ := e
  change s = unitPred
  by_contra ne
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun a => (S.pair k).weight (a,s))
    (fun a _ => (S.pair k).nonnegative _) (Finset.mem_univ r)
  rw [S.snd_law,hk,top.law] at le
  simp [certain,Ne.symm ne] at le
  exact (not_lt_of_ge le) he

/--
---
conclusion: Lax641446.ConditionalComparisons.first_clip_bound
---
Average the comparison to the constant-one predicate over the primitive mixture.
Its second marginal is concentrated on true, and its first marginal has the
original type law.
-/
theorem first_clip_bound {b j m : ℕ} (M : Tests b) (top : Anchor M.system) (length : j+m = M.context)
    (v : ℝ) (W : Response b) (accepts : M.accepts v W)
    (positive : 0 < normalizer (mixture M.system) W j m) :
    let P := mixture M.system
    mean (conditioned P W j m positive) (fun a => mean P
      (fun r => max (density P W m a r-density P W m a unitPred) 0)) ≤ M.error/(M.lower*M.p) := by
  let P := mixture M.system
  let Q := conditioned P W j m positive
  let f := density P W m
  change mean Q (fun a => mean P (fun r => max (f a r - f a unitPred) 0)) ≤ _
  simp only [P,mean_mixture]
  rw [mean_swap]
  calc
    _ ≤ mean M.system.mix (fun _ => M.error/(M.lower*M.p)) := by
      apply mean_mono; intro s; obtain ⟨k,hl,hr⟩ := top.toTop s
      have heq (a : Predicate b) : mean (M.system.law s) (fun r => max (f a r-f a unitPred) 0) =
          mean (M.system.pair k) (fun e => max (f a e.1 - f a e.2) 0) := by
        rw [← hl,← mean_first]; apply mean_congr
        intro e he; rw [top_endpoint top k hr e he]
      simp only [heq]
      exact Lax641446.ConditionalComparisons.comparison_bound M length v W accepts positive k
    _ = _ := mean_const _ _

end
end Lax641446Proofs.ConditionalComparisons
