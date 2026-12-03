import Lax641446.FourCalibration
import Lax641446Proofs.ConditionalTypes

namespace Lax641446Proofs.FourCalibration

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.FiniteWeights
open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446Proofs.PrefixLaws
open scoped Classical BigOperators
noncomputable section

theorem mean_uniform {α : Type} [Fintype α] (ne : Nonempty α) (f : α → ℝ) :
    mean (uniform α ne) f = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card]; simp [mean,uniform,← Finset.sum_mul,div_eq_mul_inv,mul_comm]

theorem mean_joint {α β : Type} [Fintype α] [Fintype β] (P : Law α) (Q : Law β) (f : α × β → ℝ) :
    mean (joint P Q) f = mean P (fun a => mean Q (fun b => f (a,b))) := by
  simp [mean,joint,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem mean_draw {q : ℕ} (D : Four q) (f : Fin D.seeds × EvenTargets → ℝ) :
    mean (draw D) f = D.average (fun e t => f (e,t)) := by
  rw [draw,mean_joint]; simp only [mean_uniform]; rfl

theorem ind_pos (v : Bool) : 0 ≤ indicator v := by cases v <;> norm_num [indicator]

theorem bool_expect (f : Bool → ℝ) : (𝔼 a, f a) = (f false+f true)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp [add_comm]

theorem answer_at (F : Fin 4 → Bool → Bool) (t : EvenTargets) (i : Fin 4) :
    answers F t i = F i (target t i) := by fin_cases i <;> rfl

def negTarget : EvenTargets ≃ EvenTargets where
  toFun t := (!t.1,!t.2.1,!t.2.2)
  invFun t := (!t.1,!t.2.1,!t.2.2)
  left_inv t := by rcases t with ⟨a,b,c⟩; simp
  right_inv t := by rcases t with ⟨a,b,c⟩; simp

theorem flip_target (t : EvenTargets) (i : Fin 4) : target (negTarget t) i = !(target t i) := by
  rcases t with ⟨a,b,c⟩; fin_cases i <;> cases a <;> cases b <;> cases c <;> decide

def bias (f : Bool → Bool) := (signed (f false)+signed (f true))/2

theorem bias_sq (f : Bool → Bool) : (bias f)^2 = indicator (isTag f) := by
  cases a : f false <;> cases b : f true <;> norm_num [bias,signed,isTag,indicator,a,b]

theorem bias_average (f : Bool → Bool) : bias f = 2*(𝔼 a, indicator (f a))-1 := by
  rw [bool_expect]; cases a : f false <;> cases b : f true <;> norm_num [bias,signed,indicator,a,b]

theorem pair_independence (F : Fin 4 → Bool → Bool) (i j : Fin 4) (ne : i ≠ j) :
    (𝔼 t, signed (answers F t i)*signed (answers F t j)) = bias (F i)*bias (F j) := by
  rw [Fintype.expect_eq_sum_div_card]
  have two : (⟨2,by decide⟩ : Fin 4)=2 := rfl
  have three : (⟨3,by decide⟩ : Fin 4)=3 := rfl
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [EvenTargets,Fintype.sum_prod_type,Fintype.sum_bool,answers,bias]
  all_goals try simp only [two,three]
  all_goals ring

theorem literal_mean {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (laws : Laws S D L) (ζ : ℝ) (H : Response b) (cal : S.calibrated ζ H) :
    |𝔼 a, bias (fun t => H (L a t))| ≤ 2*ζ := by
  let _ : Nonempty (Fin q) := ⟨⟨0,laws.nonempty⟩⟩
  have hit := cal.1 laws.literalType
  change |mean (S.law laws.literalType) (fun r => indicator (H r))-S.target laws.literalType| < ζ at hit
  rw [laws.literalLaw,laws.literalTarget,mean_map,mean_joint,mean_uniform] at hit
  simp_rw [mean_uniform] at hit
  simp_rw [bias_average]
  rw [Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const]
  exact abs_le.mpr ⟨by linarith [(abs_lt.mp hit).1], by linarith [(abs_lt.mp hit).2]⟩

theorem all_or_bad {n : ℕ} {q : Bool} (v : Bool) (f : Fin n → Bool) :
    indicator (decide (v=q)) ≤ indicator (decide (∀ i, f i=q)) +
      ∑ i, indicator (if q then v && !(f i) else f i && !v) := by
  let bad (i) := indicator (if q then v && !(f i) else f i && !v)
  have pos := Finset.sum_nonneg (s:=Finset.univ) (fun i (_ : i ∈ _) => ind_pos (if q then v && !(f i) else f i && !v))
  by_cases hv : v=q
  · subst v
    by_cases ok : ∀ i, f i=q
    · simp [ok,indicator]
    · obtain ⟨i,hi⟩ := not_forall.mp ok
      have one : bad i=1 := by cases q <;> cases z : f i <;> simp_all [bad,indicator]
      have bound := Finset.single_le_sum (s:=Finset.univ) (f:=bad) (fun i _ => ind_pos _) (Finset.mem_univ i)
      rw [one] at bound
      calc
        _ = 1 := by simp [indicator]
        _ ≤ ∑ i, bad i := bound
        _ ≤ _ := le_add_of_nonneg_left (ind_pos _)
  · simp only [hv,decide_false,indicator,ite_false,Bool.false_eq_true]
    exact add_nonneg (ind_pos _) pos

theorem constants {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (laws : Laws S D L) (ζ : ℝ) (H : Response b) (cal : S.calibrated ζ H) (sg : Bool) :
    1/8-5*ζ ≤ D.run (fun a t => H (L a t)) (fun f => indicator (all sg f)) := by
  let P := draw D
  let V (x : Fin D.seeds × EvenTargets) := H (event D L sg x)
  let f (x : Fin D.seeds × EvenTargets) (i : Fin 4) := H (selected D L sg i x)
  let B (i : Fin 4) (x : Fin D.seeds × EvenTargets) := indicator (if sg then V x && !(f x i) else f x i && !(V x))
  have fail (i : Fin 4) : mean P (B i) ≤ ζ := by
    have le := (cal.2 (laws.via sg i)).le
    change mean (S.pair (laws.via sg i)) (fun e => indicator (H e.1 && !(H e.2))) ≤ _ at le
    rw [laws.pairLaw,mean_map] at le
    cases sg <;> exact le
  have matching : 1/8-ζ ≤ mean P (fun x => indicator (decide (V x=sg))) := by
    have le := cal.1 (laws.eventType sg)
    change |mean (S.law (laws.eventType sg)) (fun r => indicator (H r))-S.target (laws.eventType sg)| < ζ at le
    rw [laws.eventLaw,mean_map,laws.eventTarget] at le
    change |mean P (fun x => indicator (V x))-(if sg then 1/8 else 7/8)| < ζ at le
    cases sg with
    | false =>
      have point (x) : indicator (decide (V x=false)) = 1-indicator (V x) := by cases V x <;> norm_num [indicator]
      simp only [point,mean_sub,mean_const]; simp only [Bool.false_eq_true,ite_false] at le
      linarith [(abs_lt.mp le).2]
    | true =>
      have point (x) : indicator (decide (V x=true)) = indicator (V x) := by cases V x <;> rfl
      simp only [point]; simp only [ite_true] at le; linarith [(abs_lt.mp le).1]
  have le := mean_mono P (fun x => all_or_bad (q:=sg) (V x) (f x))
  change _ ≤ mean P (fun x => indicator (all sg (f x)) + ∑ i, B i x) at le
  rw [mean_add,Lax641446Proofs.ConditionalTypes.mean_univ] at le
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fail i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
  have avg : mean P (fun x => indicator (all sg (f x))) =
      D.run (fun a t => H (L a t)) (fun v => indicator (all sg v)) := by
    rw [show P=draw D from rfl,mean_draw]; unfold Four.run Four.average
    apply Finset.sum_congr rfl; intro e _; congr 1
    let F (i : Fin 4) (a : Bool) := H (L (D.query e i) a)
    cases sg with
    | true =>
      have eq (t : EvenTargets) : f (e,t) = answers F t := funext fun i => (answer_at F t i).symm
      simp_rw [eq]; rfl
    | false =>
      have eq (t : EvenTargets) : f (e,t) = answers F (negTarget t) := by
        funext i; rw [answer_at,flip_target]; rfl
      simp_rw [eq]; exact Fintype.expect_equiv negTarget _ _ (fun _ => rfl)
  rw [avg] at le; linarith

/--
---
conclusion: Lax641446.FourCalibration.evidence
---
Average over the 8 even targets. Each distinct pair of target coordinates
is independent, and the pair mixing bound then controls literal correlations.
The match comparisons give the positive constant vector. Complementing all
target bits preserves even parity and gives the negative constant vector.
-/
theorem evidence {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (laws : Laws S D L) (μ ζ : ℝ) (mix : Mixing D μ) (H : Response b) (cal : S.calibrated ζ H) :
    let f := fun a t => H (L a t)
    D.Evidence f (tagFraction f) μ ζ := by
  let f := fun a t => H (L a t)
  let g (a) := bias (f a)
  let I (a) := indicator (isTag (f a))
  let δ := tagFraction f
  have avgI : (𝔼 a, I a) = δ := rfl
  have sqg : (𝔼 a, (g a)^2) = δ := by simp only [g,bias_sq]; rfl
  have sqI : (𝔼 a, (I a)^2) = δ := by
    have point (a) : (I a)^2=I a := by dsimp [I]; cases isTag (f a) <;> norm_num [indicator]
    simp only [point,avgI]
  refine ⟨constants S D L laws ζ H cal,?_,?_⟩
  · intro i j ne
    have pair := (le_abs_self _).trans (mix.pairs i j ne g)
    rw [sqg] at pair
    have bound : (𝔼 a, g a)^2 ≤ 4*ζ^2 := by
      have hb := literal_mean S D L laws ζ H cal
      change |𝔼 a, g a| ≤ 2*ζ at hb
      nlinarith [mul_self_le_mul_self (abs_nonneg _) hb,sq_abs (𝔼 a, g a)]
    change D.average _ ≤ _
    have eq : D.average (fun e t => signed (answers (fun i => f (D.query e i)) t i)*
        signed (answers (fun i => f (D.query e i)) t j)) =
        mean D.law (fun e => g (D.query e i)*g (D.query e j)) := by
      unfold Four.average; simp only [pair_independence _ i j ne]; rfl
    rw [eq]
    nlinarith [mul_nonneg mix.nonnegative (sq_nonneg (𝔼 a, g a))]
  · have pair := (le_abs_self _).trans (mix.pairs 0 1 (by decide) I)
    rw [sqI,avgI] at pair
    have point (e) : indicator (isTag (f (D.query e 0)) && !(isTag (f (D.query e 1)))) =
      I (D.query e 0)-I (D.query e 0)*I (D.query e 1) := by
      dsimp [I]; cases isTag (f (D.query e 0)) <;> cases isTag (f (D.query e 1)) <;> norm_num [indicator]
    change _ ≤ D.average (fun e _ => indicator (isTag (f (D.query e 0)) && !(isTag (f (D.query e 1)))))
    unfold Four.average; simp only [Fintype.expect_const,point]
    change _ ≤ mean D.law (fun e => I (D.query e 0)-I (D.query e 0)*I (D.query e 1))
    rw [mean_sub,mix.uniform,avgI]
    nlinarith [mul_nonneg mix.nonnegative (sq_nonneg δ)]

end
end Lax641446Proofs.FourCalibration
