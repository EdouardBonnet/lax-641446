import Lax641446.PrefixShortening
import Lax641446Proofs.ConditionalComparisons

namespace Lax641446Proofs.PrefixShortening

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446.PrefixLaws
open Lax641446.ConditionalComparisons Lax641446.PrefixShortening
open Lax641446Proofs.PrefixLaws Lax641446Proofs.ConditionalComparisons
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

def blend (I : Law α) (L : α → Law β) : Law β where
  weight r := mean I (fun s => (L s).weight r)
  nonnegative _ := mean_nonneg I fun s => (L s).nonnegative _
  total := by
    unfold mean; rw [Finset.sum_comm]; simp only [← Finset.mul_sum,Law.total,mul_one,I.total]

theorem mean_sample_blend {n : ℕ} (I : Fin n → Law α) (L : α → Law β) (f : (Fin n → β) → ℝ) :
    mean (sampled (fun i => blend (I i) L)) f =
      mean (sampled I) (fun s => mean (sampled (fun i => L (s i))) f) := sampled_mixture I L f

theorem blend_certain (s : α) (L : α → Law β) : blend (certain s) L = L s := by
  have ext (P Q : Law β) (eq : P.weight = Q.weight) : P = Q := by cases P; cases Q; congr
  exact ext _ _ (funext (fun r => mean_certain s (fun u => (L u).weight r)))

theorem weights_product {n : ℕ} (I : Fin n → Law α) (p : α → ℝ) :
    mean (sampled I) (fun s => ∏ i, p (s i)) = ∏ i, mean (I i) p := by
  simp only [mean,sampled,Fintype.prod_sum,Finset.prod_mul_distrib]

def padded {b : ℕ} (S : Primitive b) (T : Anchor S) (d : ℕ) : (k : ℕ) → Fin (d+k) → Law (Fin S.types)
  | 0 => fun _ => certain T.top
  | k+1 => Fin.cons S.mix (padded S T d k)

theorem mean_sample_certain {n : ℕ} (t : Fin n → α) (f : (Fin n → α) → ℝ) :
    mean (sampled (fun i => certain (t i))) f = f t := by
  induction n with
  | zero =>
    have h (v : Fin 0 → α) : f v = f t := congrArg f (Subsingleton.elim ..)
    simpa only [mean_const] using mean_congr (sampled (fun i => certain (t i))) (fun v _ => h v)
  | succ n ih =>
    rw [mean_cons,mean_certain,ih]
    congr; funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem all_true {b n : ℕ} : conjunction (fun _ : Fin n => (unitPred : Predicate b)) = unitPred := by
  funext x; simp [conjunction,unitPred]

theorem padded_mean {b : ℕ} (S : Primitive b) (T : Anchor S) (d k : ℕ) (f : Predicate b → ℝ) (a : Predicate b) :
    mean (sampled (fun i => blend (padded S T d k i) S.law))
      (fun r => f (meet a (conjunction r))) = iterate (mixture S) k f a := by
  induction k generalizing a with
  | zero => simp only [padded,blend_certain,T.law,mean_sample_certain,all_true,meet_unit,iterate]
  | succ k ih =>
    rw [mean_cons]; simp only [padded,Fin.cons_zero,Fin.cons_succ,conjunction_cons,← meet_assoc]
    change mean (mixture S) _ = mean (mixture S) _
    exact mean_congr _ (fun r _ => ih (meet a r))

theorem padded_target {b : ℕ} (S : Primitive b) (T : Anchor S) (d k : ℕ) :
    (∏ i, mean (padded S T d k i) S.target) = S.honest^k := by
  induction k with
  | zero => simp [padded,mean_certain,T.target]
  | succ k ih =>
    change (∏ i : Fin ((d+k)+1), mean ((Fin.cons S.mix (padded S T d k) : Fin ((d+k)+1) → Law (Fin S.types)) i) S.target) = _
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,ih,pow_succ]
    exact mul_comm ..

theorem averaged_pattern {b : ℕ} (M : Tests b) {v : ℝ} {W : Response b} (h : M.accepts v W)
    (I : Fin (M.context+1) → Law (Fin M.system.types)) :
    mean (sampled (fun i => blend (I i) M.system.law)) (fun r => indicator (W (conjunction r)))
      ≤ v*(M.upper*(∏ i, mean (I i) M.system.target)+M.error) := by
  rw [mean_sample_blend]
  have le := mean_mono (sampled I) h.2.2.2.1
  change mean (sampled I) _ ≤ _
  refine le.trans_eq ?_
  simp only [mean_scale,mean_add,mean_const,Tests.expected,weights_product]

theorem averaged_order {b : ℕ} (M : Tests b) {v : ℝ} {W : Response b} (h : M.accepts v W)
    (k : Fin M.system.orders) (I : Fin M.context → Law (Fin M.system.types)) :
    mean (M.system.pair k) (fun e => mean (sampled (fun i => blend (I i) M.system.law))
      (fun r => indicator (W (meet (conjunction r) e.1) && !(W (meet (conjunction r) e.2))))) ≤ M.error*v := by
  simp_rw [mean_sample_blend]
  rw [mean_swap (M.system.pair k) (sampled I)]
  have avg := mean_mono (sampled I) (h.2.2.2.2 k)
  rw [mean_const] at avg
  simpa only [Tests.violation,mean,sampled,conjunction_cons,meet_comm (conjunction _)] using avg

/--
---
conclusion: Lax641446.PrefixShortening.pattern_bound
---
Mix the first types independently and put the remaining types at the all-true
predicate. The resulting expected target is the honest probability to the
power given by the retained length.
-/
theorem pattern_bound {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (j : ℕ) (hj : j ≤ M.context+1) :
    success (mixture M.system) W j unitPred ≤ v*(M.upper*M.system.honest^j+M.error) := by
  let d := M.context+1-j
  have E : d+j=M.context+1 := Nat.sub_add_cancel hj
  have gen {n : ℕ} (en : n=M.context+1) (I : Fin n → Law (Fin M.system.types)) :
      mean (sampled (fun i => blend (I i) M.system.law)) (fun r => indicator (W (conjunction r)))
        ≤ v*(M.upper*(∏ i, mean (I i) M.system.target)+M.error) := by subst n; exact averaged_pattern M h I
  have avg := gen E (padded M.system T d j)
  have eq := padded_mean M.system T d j (fun r => indicator (W r)) unitPred
  simp only [unit_meet] at eq
  rw [eq,padded_target] at avg; exact avg

theorem drop_one {b : ℕ} (M : Tests b) (T : Anchor M.system) {v : ℝ} {W : Response b}
    (h : M.accepts v W) (k : ℕ) (hk : k ≤ M.context) :
    let P := mixture M.system
    mean (productLaw P k) (fun a => mean P (fun r => indicator (W (meet a r) && !(W a)))) ≤ M.error*v := by
  let P := mixture M.system
  let B := productLaw P k
  let loss (a r s : Predicate b) := indicator (W (meet a r) && !(W (meet a s)))
  let d := M.context-k
  have E : d+k=M.context := Nat.sub_add_cancel hk
  have gen {n : ℕ} (en : n=M.context) (t : Fin M.system.orders) (I : Fin n → Law (Fin M.system.types)) :
      mean (M.system.pair t) (fun e => mean (sampled (fun i => blend (I i) M.system.law))
        (fun r => loss (conjunction r) e.1 e.2)) ≤ M.error*v := by subst n; exact averaged_order M h t I
  have order (t : Fin M.system.orders) :
      mean (M.system.pair t) (fun e => mean B (fun a => loss a e.1 e.2)) ≤ M.error*v := by
    have le := gen E t (padded M.system T d k)
    have eq (e : Predicate b × Predicate b) := padded_mean M.system T d k (fun a => loss a e.1 e.2) unitPred
    simp only [unit_meet,← prior_mean] at eq
    simpa only [eq] using le
  have byType (s : Fin M.system.types) :
      mean (M.system.law s) (fun r => mean B (fun a => loss a r unitPred)) ≤ M.error*v := by
    obtain ⟨t,hl,hr⟩ := T.toTop s
    rw [← hl,← mean_first]
    refine le_trans (mean_congr (M.system.pair t) (g:=fun e => mean B (fun a => loss a e.1 e.2))
      (fun e he => by rw [top_endpoint T t hr e he])).le (order t)
  have le := mean_mono M.system.mix byType
  rw [← mean_mixture,mean_const,mean_swap] at le
  simpa only [loss,meet_unit] using le

theorem append_sample {b : ℕ} (P : Law (Predicate b)) (j : ℕ) (f : Predicate b → ℝ) :
    mean (productLaw P j) (fun a => mean P (fun r => f (meet a r))) =
      mean (productLaw P (j+1)) f := by
  rw [prior_mean,prior_mean,iterate_add]; rfl

/--
---
conclusion: Lax641446.PrefixShortening.lost_bound
---
After deleting the next coordinate, loss of success either occurs at that
deletion or among the remaining deletions. Each single deletion is a lifted
comparison to true with all previous deleted coordinates fixed to true.
-/
theorem lost_bound {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (j n : ℕ) (length : j+n ≤ M.context+1) :
    lost (mixture M.system) W j n ≤ n*(M.error*v) := by
  let P := mixture M.system
  induction n generalizing j with
  | zero =>
    have pt (a : Predicate b) : (if W a then (0 : ℝ) else success P W 0 a) = 0 := by
      cases eq : W a <;> simp [success,iterate,eq,indicator]
    change mean (productLaw P j) (fun a => if W a then 0 else success P W 0 a) ≤ _
    simp only [pt,mean_const,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    let G (a : Predicate b) := if W a then 0 else success P W n a
    let E (a r : Predicate b) := indicator (W (meet a r) && !(W a))
    have point (a : Predicate b) : (if W a then 0 else success P W (n+1) a) ≤
        mean P (fun r => E a r+G (meet a r)) := by
      cases ha : W a with
      | false =>
        change mean P (fun r => success P W n (meet a r)) ≤ _
        apply mean_mono; intro r; cases hr : W (meet a r) <;>
          simp [G,E,ha,hr,indicator,(success_range P W n (meet a r)).2]
      | true =>
        apply mean_nonneg; intro r; cases hr : W (meet a r) <;> simp [G,E,ha,hr,indicator,success_nonnegative]
    have step := mean_mono (productLaw P j) point
    simp_rw [mean_add] at step; rw [append_sample] at step
    change lost P W j (n+1) ≤ _
    refine step.trans ?_
    have one := drop_one M T h j (by omega)
    have more := ih (j+1) (by omega)
    change _ ≤ (n:ℝ)*(M.error*v) at more
    change mean (productLaw P j) (fun a => mean P (E a))+lost P W (j+1) n ≤ _
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    exact add_le_add one more

theorem iid_eq {b : ℕ} (M : Tests b) (W : Response b) : M.iid W =
    success (mixture M.system) W (M.context+1) unitPred := by
  have eq := prior_mean (mixture M.system) (M.context+1) (fun r => indicator (W r))
  rw [productLaw,mean_map] at eq; exact eq

/--
---
conclusion: Lax641446.PrefixShortening.normalization
---
The lifted comparisons preserve at least one successful outcome after every
predicate has been replaced by true. The pattern consisting entirely of the
constant-one type therefore succeeds with probability 1.
-/
theorem normalization {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (small : (M.context+1 : ℕ)*M.error < M.lower*M.p) :
    W unitPred = true ∧ 1/(M.upper+M.error) ≤ v ∧ M.lower*M.p/(M.upper+M.error) ≤ M.iid W := by
  let t := M.context+1
  have yes : W unitPred = true := by
    cases eq : W unitPred with
    | true => rfl
    | false =>
      have short := Lax641446.PrefixShortening.lost_bound M T v W h 0 t (by omega)
      rw [lost,prior_mean] at short
      simp only [iterate,eq,Bool.false_eq_true,ite_false] at short
      have strict : (t:ℝ)*M.error*v < M.lower*M.p*v := mul_lt_mul_of_pos_right small h.1
      have signal := h.2.2.1
      dsimp only [t] at short strict
      rw [← iid_eq] at short
      linarith
  have zero := Lax641446.PrefixShortening.pattern_bound M T v W h 0 (Nat.zero_le _)
  simp only [success,iterate,yes,indicator,pow_zero,mul_one] at zero
  have pos : 0 < M.upper+M.error := add_pos_of_nonneg_of_pos M.upper_nonneg M.error_pos
  have bound : 1/(M.upper+M.error) ≤ v := (div_le_iff₀ pos).mpr zero
  refine ⟨yes,bound,?_⟩
  calc
    _ = (M.lower*M.p)*(1/(M.upper+M.error)) := by ring
    _ ≤ (M.lower*M.p)*v := mul_le_mul_of_nonneg_left bound (mul_nonneg M.lower_pos.le (pow_nonneg M.honest_pos.le _))
    _ = M.lower*v*M.p := by ring
    _ ≤ _ := h.2.2.1

end
end Lax641446Proofs.PrefixShortening
