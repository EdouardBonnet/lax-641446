import Lax641446.TagDichotomy
import Mathlib.Tactic

namespace Lax641446Proofs.TagDichotomy

open Lax641446.TagDichotomy Lax641446.FiniteWeights
open scoped BigOperators
noncomputable section

private def flip : EvenTargets ≃ EvenTargets where
  toFun t := (!t.1,!t.2.1,t.2.2)
  invFun t := (!t.1,!t.2.1,t.2.2)
  left_inv t := by rcases t with ⟨a,b,c⟩; simp
  right_inv t := by rcases t with ⟨a,b,c⟩; simp

private theorem flip_two (F : Fin 4 → Bool → Bool) (h₀ : F 0 false = F 0 true)
    (h₁ : F 1 false ≠ F 1 true) (t : EvenTargets) :
    indicator (odd (answers F t)) + indicator (odd (answers F (flip t))) = 1 := by
  rcases t with ⟨a,b,c⟩
  have first : F 0 (!a) = F 0 a := by cases a <;> simp [h₀]
  have second : F 1 (!b) = !(F 1 b) := by
    cases b <;> cases hf : F 1 false <;> cases ht : F 1 true <;> simp_all
  have same : ((!a) ^^ ((!b) ^^ c)) = (a ^^ (b ^^ c)) := by cases a <;> cases b <;> cases c <;> decide
  change indicator ((F 0 a) ^^ ((F 1 b) ^^ ((F 2 c) ^^ (F 3 (a ^^ (b ^^ c)))))) +
    indicator ((F 0 (!a)) ^^ ((F 1 (!b)) ^^ ((F 2 c) ^^ (F 3 ((!a) ^^ ((!b) ^^ c)))))) = 1
  rw [first,second,same]
  generalize F 0 a = u
  generalize F 1 b = v
  generalize F 2 c = w
  generalize F 3 (a ^^ (b ^^ c)) = z
  cases u <;> cases v <;> cases w <;> cases z <;> norm_num [indicator]

private theorem local_half (F : Fin 4 → Bool → Bool) :
    indicator (isTag (F 0) && !(isTag (F 1))) ≤ 2*(𝔼 t, indicator (odd (answers F t))) := by
  let neg (t : EvenTargets) := indicator (odd (answers F t))
  by_cases h : (isTag (F 0) && !(isTag (F 1))) = true
  · have dec : F 0 false = F 0 true ∧ F 1 false ≠ F 1 true := by simpa [isTag] using h
    have id : (𝔼 t, (neg t+neg (flip t))) = 1 := by
      simp only [neg,flip_two F dec.1 dec.2,Fintype.expect_const]
    have perm : (𝔼 t, neg (flip t)) = 𝔼 t, neg t := Fintype.expect_equiv flip _ _ (fun _ => rfl)
    rw [Finset.expect_add_distrib,perm] at id
    rw [h]
    change 1 ≤ 2*(𝔼 t, neg t)
    linarith
  · have pos : 0 ≤ 𝔼 t, neg t := Finset.expect_nonneg (fun t _ => by
      change 0 ≤ indicator _; unfold indicator; split <;> norm_num)
    have no : (isTag (F 0) && !(isTag (F 1))) = false := Bool.eq_false_iff.mpr h
    rw [no]; change 0 ≤ 2*(𝔼 t, neg t); linarith

private def cross (f : Fin 4 → Bool) (i j : Fin 4) := signed (f i)*signed (f j)

private theorem four_signs (f : Fin 4 → Bool) :
    4*indicator (odd f)+16*(indicator (all true f)+indicator (all false f)) =
    4+2*(cross f 0 1+cross f 0 2+cross f 0 3+cross f 1 2+cross f 1 3+cross f 2 3) := by
  have all_iff (s : Bool) : (∀ i, f i=s) ↔ f 0=s ∧ f 1=s ∧ f 2=s ∧ f 3=s := by
    constructor
    · exact fun h => ⟨h _,h _,h _,h _⟩
    · rintro ⟨a,b,c,d⟩ i; fin_cases i <;> assumption
  cases a : f 0 <;> cases b : f 1 <;> cases c : f 2 <;> cases d : f 3 <;>
    norm_num [odd,all,all_iff,cross,signed,indicator,a,b,c,d]

private theorem add {q : ℕ} (D : Four q) (L : Fin q → Bool → Bool) (f g : (Fin 4 → Bool) → ℝ) :
    D.run L (fun v => f v+g v) = D.run L f+D.run L g := by
  simp only [Four.run,Four.average,Finset.expect_add_distrib,mul_add,Finset.sum_add_distrib]

private theorem scale {q : ℕ} (D : Four q) (L : Fin q → Bool → Bool) (c : ℝ) (f : (Fin 4 → Bool) → ℝ) :
    D.run L (fun v => c*f v) = c*D.run L f := by
  simp only [Four.run,Four.average,← Finset.mul_expect,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro _ _; ring

private theorem const {q : ℕ} (D : Four q) (L : Fin q → Bool → Bool) (c : ℝ) :
    D.run L (fun _ => c) = c := by
  simp [Four.run,Four.average,← Finset.sum_mul,D.law.total]

/--
---
conclusion: Lax641446.TagDichotomy.negative_product
---
The square of the sum of four signs counts the constant patterns with
coefficient 16 and the odd patterns with coefficient 4. Summing the six
pair bounds and subtracting the constant-pattern masses bounds the latter.
-/
theorem negative_product {q : ℕ} (D : Four q) (L : Fin q → Bool → Bool) (δ mix ζ : ℝ)
    (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1) (evidence : D.Evidence L δ mix ζ) :
    D.run L (fun f => indicator (odd f)) ≤ 3*mix*δ+52*ζ := by
  obtain ⟨constants,pairs,_⟩ := evidence
  let neg (f : Fin 4 → Bool) := indicator (odd f)
  have sq := congrArg (D.run L) (funext four_signs)
  simp only [add,scale,const] at sq
  have pair_sum : D.run L (fun f => cross f 0 1)+D.run L (fun f => cross f 0 2)+
      D.run L (fun f => cross f 0 3)+D.run L (fun f => cross f 1 2)+
      D.run L (fun f => cross f 1 3)+D.run L (fun f => cross f 2 3) ≤ 6*(4*ζ^2+mix*δ) := by
    unfold cross
    linarith only [pairs 0 1 (by decide),pairs 0 2 (by decide),pairs 0 3 (by decide),
      pairs 1 2 (by decide),pairs 1 3 (by decide),pairs 2 3 (by decide)]
  have prod : D.run L neg ≤ 3*mix*δ+40*ζ+12*ζ^2 := by
    dsimp [neg]; linarith only [sq,pair_sum,constants true,constants false]
  exact prod.trans (by nlinarith only [mul_nonneg hζ₀ (sub_nonneg.mpr hζ)])

/--
---
conclusion: Lax641446.TagDichotomy.dichotomy
---
Flip the first 2 target bits simultaneously. On a tag followed by a dictator this
involution reverses the four-sign product and preserves the uniform even-target law.
The squared-sum identity on the 16 sign vectors bounds the probability of negative
product using just the 6 correlations and the 2 constant-vector probabilities.
-/
theorem dichotomy {q : ℕ} (D : Four q) (L : Fin q → Bool → Bool) (δ mix ζ : ℝ)
    (hδ : 0 ≤ δ) (hmix : mix ≤ 1/28) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1) (evidence : D.Evidence L δ mix ζ) :
    δ ≤ 416*ζ ∨ 1-δ ≤ 7*mix+208*ζ := by
  have mixed := evidence.2.2
  let neg (f : Fin 4 → Bool) := indicator (odd f)
  have mixedBound : δ*(1-δ)-mix*δ ≤ 2*D.run L neg := by
    refine mixed.trans ?_
    unfold Four.run Four.average
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => by
      rw [Fintype.expect_const,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (local_half (fun i => L (D.query e i))) (D.law.nonnegative e))
  have prod := Lax641446.TagDichotomy.negative_product D L δ mix ζ hζ₀ hζ evidence
  have qineq : δ*(1-δ) ≤ 7*mix*δ+104*ζ := by
    change δ*(1-δ)-mix*δ ≤ 2*D.run L (fun f => indicator (odd f)) at mixedBound
    nlinarith only [mixedBound,prod,mul_nonneg hζ₀ (sub_nonneg.mpr hζ)]
  by_cases half : δ ≤ 1/2
  · left; nlinarith only [qineq,mul_nonneg hδ (sub_nonneg.mpr half),mul_nonneg hδ (sub_nonneg.mpr hmix)]
  · right
    by_contra! large
    have positive : 0 < 1-δ-7*mix-208*ζ := by linarith
    nlinarith only [qineq,mul_pos (sub_pos.mpr (lt_of_not_ge half)) positive,
      mul_nonneg hζ₀ (sub_nonneg.mpr (le_of_lt (lt_of_not_ge half))),positive]

end
end Lax641446Proofs.TagDichotomy
