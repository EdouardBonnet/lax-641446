import Lax641446.EntropyRounding

/-!
---
title: The conditional next-predicate law of a successful conjunction
type: construction
---
A prefix of independent predicates affects the remaining success probability only
through its conjunction. Weighting a prefix by its success probability gives its
law conditional on success. The same construction gives the next-predicate density.
-/

namespace Lax641446.PrefixLaws

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights
open scoped Classical
noncomputable section

def certain {α : Type} [Fintype α] (x : α) : Law α where
  weight y := if x=y then 1 else 0
  nonnegative y := by split <;> norm_num
  total := by simp

def mapLaw {α β : Type} [Fintype α] [Fintype β] (P : Law α) (f : α → β) : Law β where
  weight b := ∑ a, if f a=b then P.weight a else 0
  nonnegative _ := Finset.sum_nonneg (fun a _ => by split <;> first | exact P.nonnegative a | exact le_rfl)
  total := by rw [Finset.sum_comm]; simpa using P.total

def sampled {α : Type} [Fintype α] {n : ℕ} (L : Fin n → Law α) : Law (Fin n → α) where
  weight a := ∏ i, (L i).weight (a i)
  nonnegative a := Finset.prod_nonneg fun i _ => (L i).nonnegative (a i)
  total := by rw [← Fintype.prod_sum]; simp only [Law.total,Finset.prod_const_one]

def mixture {b : ℕ} (S : Primitive b) : Law (Predicate b) where
  weight := S.mixture
  nonnegative r := Finset.sum_nonneg fun i _ => mul_nonneg (S.mix.nonnegative i) ((S.law i).nonnegative r)
  total := by
    unfold Primitive.mixture
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Law.total,mul_one,S.mix.total]

def meet {b : ℕ} (a r : Predicate b) : Predicate b := fun x => a x && r x

def unitPred {b : ℕ} : Predicate b := fun _ => true

/-- Expectation after appending independent predicates to the fixed prefix $a$. -/
def iterate {b : ℕ} (P : Law (Predicate b)) : ℕ → (Predicate b → ℝ) → Predicate b → ℝ
  | 0, f, a => f a
  | n+1, f, a => mean P (fun r => iterate P n f (meet a r))

def productLaw {b : ℕ} (P : Law (Predicate b)) (n : ℕ) :=
  mapLaw (sampled (fun _ : Fin n => P)) conjunction

def success {b : ℕ} (P : Law (Predicate b)) (W : Response b) (n : ℕ) :=
  iterate P n (fun r => indicator (W r))

theorem success_nonnegative {b : ℕ} (P : Law (Predicate b)) (W : Response b) (n : ℕ) (a : Predicate b) :
    0 ≤ success P W n a := by
  induction n generalizing a with
  | zero => cases h : W a <;> simp [success,iterate,indicator,h]
  | succ n ih => exact Finset.sum_nonneg fun r _ => mul_nonneg (P.nonnegative r) (ih (meet a r))

def posterior {α : Type} [Fintype α] (P : Law α) (z : α → ℝ) (nz : ∀ a, 0 ≤ z a)
    (positive : 0 < mean P z) : Law α where
  weight a := P.weight a*z a / mean P z
  nonnegative a := div_nonneg (mul_nonneg (P.nonnegative a) (nz a)) positive.le
  total := by rw [← Finset.sum_div]; exact div_self positive.ne'

/-- Use a zero density on zero-likelihood prefixes, which have zero posterior mass. -/
def density {b : ℕ} (P : Law (Predicate b)) (W : Response b) (m : ℕ) (a r : Predicate b) :=
  success P W m (meet a r) / success P W (m+1) a

def normalizer {b : ℕ} (P : Law (Predicate b)) (W : Response b) (j m : ℕ) :=
  mean (productLaw P j) (success P W (m+1))

def conditioned {b : ℕ} (P : Law (Predicate b)) (W : Response b) (j m : ℕ)
    (positive : 0 < normalizer P W j m) :=
  posterior (productLaw P j) (success P W (m+1)) (success_nonnegative P W (m+1)) positive

axiom law_iterate {b : ℕ} (P : Law (Predicate b)) (n : ℕ) (f : Predicate b → ℝ) (a : Predicate b) :
    mean (productLaw P n) (fun r => f (meet a r)) = iterate P n f a

axiom density_normalized {b : ℕ} (P : Law (Predicate b)) (W : Response b) (m : ℕ) (a : Predicate b)
    (positive : 0 < success P W (m+1) a) : mean P (density P W m a) = 1

end
end Lax641446.PrefixLaws
