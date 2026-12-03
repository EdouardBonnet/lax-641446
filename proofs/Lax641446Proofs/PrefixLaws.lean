import Lax641446.PrefixLaws
import Mathlib.Tactic

namespace Lax641446Proofs.PrefixLaws

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446.PrefixLaws
open scoped Classical
noncomputable section

section Mean
variable {α β : Type} [Fintype α] [Fintype β]

theorem mean_mono (P : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : mean P f ≤ mean P g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonnegative a)

@[simp] theorem mean_const (P : Law α) (c : ℝ) : mean P (fun _ => c) = c := by
  simp [mean,← Finset.sum_mul,P.total]

theorem mean_congr (P : Law α) {f g : α → ℝ} (eq : ∀ a, 0 < P.weight a → f a=g a) : mean P f = mean P g := by
  apply Finset.sum_congr rfl
  intro a _
  rcases eq_or_lt_of_le (P.nonnegative a) with h|h
  · simp [← h]
  · rw [eq a h]

theorem mean_add (P : Law α) (f g : α → ℝ) : mean P (fun a => f a+g a) = mean P f+mean P g := by
  simp [mean,mul_add,Finset.sum_add_distrib]

theorem mean_sub (P : Law α) (f g : α → ℝ) : mean P (fun a => f a-g a) = mean P f-mean P g := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_scale (P : Law α) (c : ℝ) (f : α → ℝ) : mean P (fun a => c*f a) = c*mean P f := by
  simp only [mean,Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_div (P : Law α) (c : ℝ) (f : α → ℝ) : mean P (fun a => f a/c) = mean P f/c := by
  simp [mean,← Finset.sum_div,mul_div_assoc']

theorem mean_swap (P : Law α) (Q : Law β) (f : α → β → ℝ) :
    mean P (fun a => mean Q (f a)) = mean Q (fun b => mean P (fun a => f a b)) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem mean_map (P : Law α) (f : α → β) (g : β → ℝ) :
    mean (mapLaw P f) g = mean P (fun a => g (f a)) := by
  simp only [mean,mapLaw,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

theorem mean_nonneg (P : Law α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ mean P f := by
  simpa only [mean_const] using mean_mono P h

theorem mean_zero_of_nonneg (P : Law α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) (hz : mean P f = 0)
    (a : α) (ha : 0 < P.weight a) : f a = 0 := by
  have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => P.weight i*f i)
    (fun i _ => mul_nonneg (P.nonnegative i) (h i)) (Finset.mem_univ a)
  change P.weight a*f a ≤ mean P f at le
  rw [hz] at le
  exact le_antisymm (by by_contra! pos; exact (not_lt_of_ge le) (mul_pos ha pos)) (h a)

theorem mean_posterior (P : Law α) (z : α → ℝ) (nz : ∀ a, 0 ≤ z a)
    (positive : 0 < mean P z) (f : α → ℝ) :
    mean (posterior P z nz positive) f = mean P (fun a => z a*f a)/mean P z := by
  simp only [mean,posterior,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Mean

theorem mean_cons {α : Type} [Fintype α] {n : ℕ} (L : Fin (n+1) → Law α)
    (f : (Fin (n+1) → α) → ℝ) :
    mean (sampled L) f = mean (L 0) (fun a => mean (sampled (fun i => L i.succ)) (fun v => f (Fin.cons a v))) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => α)
  have h := Equiv.sum_comp e (fun v => (∏ i, (L i).weight (v i))*f v)
  rw [Fintype.sum_prod_type] at h
  change (∑ v, (∏ i, (L i).weight (v i))*f v) = _
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mean,sampled,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by
    change (∏ i, (L i).weight ((Fin.cons a v : Fin (n+1) → α) i))*f (Fin.cons a v) = _
    rw [Fin.prod_univ_succ]; simp [mul_assoc]

@[simp] theorem meet_unit {b : ℕ} (a : Predicate b) : meet a unitPred = a := by funext x; simp [meet,unitPred]
@[simp] theorem unit_meet {b : ℕ} (a : Predicate b) : meet unitPred a = a := by funext x; simp [meet,unitPred]
theorem meet_assoc {b : ℕ} (a r s : Predicate b) : meet (meet a r) s = meet a (meet r s) := by
  funext x; simp [meet,Bool.and_assoc]
theorem meet_comm {b : ℕ} (a r : Predicate b) : meet a r = meet r a := by funext x; exact Bool.and_comm ..
theorem meet_swap {b : ℕ} (a r s : Predicate b) : meet (meet a r) s = meet (meet a s) r := by
  rw [meet_assoc,meet_comm r s,← meet_assoc]

@[simp] theorem conjunction_empty {b : ℕ} (v : Fin 0 → Predicate b) : conjunction v = unitPred := by
  funext x; simp [conjunction,unitPred]

theorem conjunction_cons {b n : ℕ} (a : Predicate b) (v : Fin n → Predicate b) :
    conjunction (Fin.cons a v) = meet a (conjunction v) := by
  funext x; simp [conjunction,meet,Fin.forall_fin_succ]

/--
---
conclusion: Lax641446.PrefixLaws.law_iterate
---
Separate the first sample in the finite product. Its predicate is intersected
with the existing prefix and the remaining samples have their original product law.
-/
theorem law_iterate {b : ℕ} (P : Law (Predicate b)) (n : ℕ) (f : Predicate b → ℝ) (a : Predicate b) :
    mean (productLaw P n) (fun r => f (meet a r)) = iterate P n f a := by
  induction n generalizing a with
  | zero =>
    rw [productLaw,mean_map]
    simp only [conjunction_empty,meet_unit,mean_const,iterate]
  | succ n ih =>
    rw [productLaw,mean_map,mean_cons]
    change mean P _ = mean P _
    apply mean_congr; intro r _
    simp only [conjunction_cons,← meet_assoc]
    simpa only [productLaw,mean_map] using ih (meet a r)

theorem iterate_add {b : ℕ} (P : Law (Predicate b)) (j k : ℕ) (f : Predicate b → ℝ) (a : Predicate b) :
    iterate P (j+k) f a = iterate P j (iterate P k f) a := by
  induction j generalizing a with
  | zero => simp [iterate]
  | succ j ih =>
    rw [Nat.succ_add]; simp only [iterate,ih]

theorem prior_mean {b : ℕ} (P : Law (Predicate b)) (n : ℕ) (f : Predicate b → ℝ) :
    mean (productLaw P n) f = iterate P n f unitPred := by
  simpa only [unit_meet] using Lax641446.PrefixLaws.law_iterate P n f unitPred

theorem iterate_nonneg {b : ℕ} (P : Law (Predicate b)) (n : ℕ) {f : Predicate b → ℝ} (h : ∀ a, 0 ≤ f a)
    (a : Predicate b) : 0 ≤ iterate P n f a := by
  induction n generalizing a with
  | zero => exact h a
  | succ n ih => exact mean_nonneg P fun r => ih _

theorem success_range {b : ℕ} (P : Law (Predicate b)) (W : Response b) (n : ℕ) (a : Predicate b) :
    0 ≤ success P W n a ∧ success P W n a ≤ 1 := by
  induction n generalizing a with
  | zero => cases eq : W a <;> simp [success,iterate,eq,indicator]
  | succ n ih =>
    refine ⟨mean_nonneg P (fun r => (ih (meet a r)).1),?_⟩
    change mean P (fun r => success P W n (meet a r)) ≤ 1
    simpa only [mean_const] using mean_mono P (fun r => (ih (meet a r)).2)

theorem density_bounds {b : ℕ} (P : Law (Predicate b)) (W : Response b) (n : ℕ) (a r : Predicate b) :
    0 ≤ density P W n a r ∧ density P W n a r ≤ 1/success P W (n+1) a :=
  ⟨div_nonneg (success_range ..).1 (success_range ..).1,
   div_le_div_of_nonneg_right (success_range ..).2 (success_range ..).1⟩

/--
---
conclusion: Lax641446.PrefixLaws.density_normalized
---
Average the next success likelihood over its fresh predicate. The numerator sums
to the prefix likelihood, which is positive under the success-conditioned law.
-/
theorem density_normalized {b : ℕ} (P : Law (Predicate b)) (W : Response b) (m : ℕ) (a : Predicate b)
    (positive : 0 < success P W (m+1) a) : mean P (density P W m a) = 1 := by
  unfold density; rw [mean_div]; exact div_self positive.ne'

end
end Lax641446Proofs.PrefixLaws
