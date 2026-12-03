import Lax641446.SumRectangles
import Lax641446Proofs.TripleCalibration

namespace Lax641446Proofs.SumRectangles

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.FiniteWeights
open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446.TripleCalibration
open Lax641446.SignedRectangles Lax641446.SumRectangles
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration Lax641446Proofs.TripleCalibration
open scoped BigOperators Classical
noncomputable section

theorem uniform_cross {q : ℕ} (f : Fin (q*q) → ℝ) :
    (𝔼 a, f a) = pair (fun i j => f (finProdFinEquiv (i,j))) := by
  have e := Fintype.expect_equiv (finProdFinEquiv (m:=q) (n:=q))
    (fun a => f (finProdFinEquiv a)) f (fun _ => rfl)
  rw [← e]
  simp only [pair,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Finset.sum_div,div_div]

theorem sum_tags {q : ℕ} (hq : 0 < q) (B : Fin q → Bool) (F : Fin q → Fin q → Bool → Bool)
    (bound : ℝ) (cl : ∀ s, classMiss B F s ≤ bound) :
    1/2-2*bound ≤ pair (fun i j => indicator (isTag (F i j))) := by
  let P := indices q hq
  let r := classMass B true
  let ab (s : Bool) (i j : Fin q) := indicator (decide (B i=s ∧ B j=s))
  let missing (s : Bool) (i j : Fin q) := indicator (decide (B i=s ∧ B j=s ∧ ∃ a, F i j a≠s))
  let V (i j : Fin q) := indicator (isTag (F i j))
  have pt (i j) : ab true i j+ab false i j-missing true i j-missing false i j ≤ V i j := by
    cases x : B i <;> cases y : B j <;> cases a : F i j false <;> cases b : F i j true <;>
      norm_num [ab,missing,V,isTag,x,y,a,b,indicator,Bool.exists_bool]
  have avg := mean_mono P (fun i => mean_mono P (pt i))
  simp_rw [mean_sub,mean_add] at avg
  have eq (f : Fin q → Fin q → ℝ) : mean P (fun i => mean P (f i))=pair f := by simp [P,indices,mean_uniform,pair]
  rw [eq,eq,eq,eq,eq] at avg
  have other : classMass B false = 1-r := by
    have pt (i : Fin q) : (if B i=false then (1:ℝ) else 0)=1-(if B i=true then 1 else 0) := by cases B i <;> norm_num
    let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
    simp only [classMass,r,pt,Finset.expect_sub_distrib,Fintype.expect_const]
  change (pair (ab true)+pair (ab false)-classMiss B F true)-classMiss B F false ≤ pair V at avg
  rw [show pair (ab true)=r^2 from both_mean B true hq,show pair (ab false)=(1-r)^2 from
    (both_mean B false hq).trans (congrArg (·^2) other)] at avg
  nlinarith only [avg,cl true,cl false,sq_nonneg (r-1/2)]

theorem class_error {q : ℕ} (hq : 0 < q) (B : Fin q → Bool) (F : Fin q → Fin q → Bool → Bool) (s : Bool) :
    classError B (fun i j => F i j false) s ≤ classMiss B F s := by
  let P := indices q hq
  have h (i j : Fin q) : (if B i=s ∧ B j=s then disagree (F i j false) s else 0) ≤
      indicator (decide (B i=s ∧ B j=s ∧ ∃ a, F i j a ≠ s)) := by
    by_cases c : B i=s ∧ B j=s
    · by_cases y : F i j false=s
      · simp [c,disagree,y]; exact ind_pos _
      · simp [c,disagree,y,show ∃ a, F i j a ≠ s from ⟨false,y⟩,indicator]
    · rw [if_neg c]; exact ind_pos _
  simpa only [P,indices,mean_uniform,pair,classError,classMiss] using mean_mono P (fun i => mean_mono P (h i))

theorem odd_fixed {q : ℕ} (hq : 0 < q) (D : Four q) (f : Fin q → Bool → Bool) (μ ζ : ℝ) (mix : Mixing D μ)
    (ζ₀ : 0 ≤ ζ) (ζ₁ : ζ ≤ 1) (ev : D.Evidence f (tagFraction f) μ ζ) (e : ℝ) (few : 1-tagFraction f ≤ e) :
    mean D.law (fun s => indicator (odd (fun i => f (D.query s i) false))) ≤ 3*μ+52*ζ+4*e := by
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let N (a : Fin q) := 1-indicator (isTag (f a))
  have en : (𝔼 a, N a)=1-tagFraction f := by simp only [N,Finset.expect_sub_distrib,Fintype.expect_const,tagFraction]
  have nne (a : Fin q) : 0 ≤ N a := by dsimp [N]; cases isTag (f a) <;> norm_num [indicator]
  have single (s : Fin D.seeds) (t : EvenTargets) :
      indicator (odd (fun i => f (D.query s i) false)) ≤
        indicator (odd (answers (fun i => f (D.query s i)) t)) + ∑ i, N (D.query s i) := by
    by_cases good : ∀ i, isTag (f (D.query s i)) = true
    · have eq : answers (fun i => f (D.query s i)) t = fun i => f (D.query s i) false :=
        funext fun i => (answer_at _ _ _).trans (bit_complete _ _ (good i))
      rw [eq]; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => nne _))
    · obtain ⟨i,hi⟩ := not_forall.mp good
      have one : N (D.query s i)=1 := by dsimp [N]; simp [Bool.eq_false_iff.mpr hi,indicator]
      have sum := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => N (D.query s i)) (fun i _ => nne _) (Finset.mem_univ i)
      rw [one] at sum
      have le : indicator (odd (fun i => f (D.query s i) false)) ≤ 1 := by unfold indicator; split <;> norm_num
      linarith [ind_pos (odd (answers (fun i => f (D.query s i)) t))]
  have averaged := mean_mono D.law (fun s => mean_mono (uniform EvenTargets inferInstance) (single s))
  simp_rw [mean_add,mean_const,mean_uniform] at averaged
  rw [Lax641446Proofs.ConditionalTypes.mean_univ] at averaged
  simp_rw [mix.uniform,en] at averaged
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at averaged
  change _ ≤ D.run f (fun v => indicator (odd v))+4*(1-tagFraction f) at averaged
  have prod := Lax641446.TagDichotomy.negative_product D f _ μ ζ ζ₀ ζ₁ ev
  have d : tagFraction f ≤ 1 := by
    have h := Finset.expect_le_expect (s:=Finset.univ) (fun (a : Fin q) _ => (show indicator (isTag (f a)) ≤ (1:ℝ) by unfold indicator; split <;> norm_num))
    exact h.trans_eq (Fintype.expect_const _)
  nlinarith [mul_le_mul_of_nonneg_left d mix.nonnegative]

theorem replace_pair {q : ℕ} (hq : 0 < q) (D : Four q) (μ : ℝ) (mix : Mixing D μ) (f : Fin q → Bool) :
    pair (fun x y => disagree (f x) (f y)) ≤ mean D.law (fun e => disagree (f (D.query e 0)) (f (D.query e 1)))+μ/2 := by
  let P := indices q hq
  let I (x) := indicator (f x)
  let r := mean P I
  have eq (x y) : disagree (f x) (f y) = I x+I y-2*(I x*I y) := by
    dsimp [I]; cases f x <;> cases f y <;> norm_num [indicator,disagree]
  have ap := mix.pairs 0 1 (by decide) I
  have sq (i) : (I i)^2=I i := by dsimp [I]; cases f i <;> norm_num [indicator]
  simp only [sq] at ap
  have mx : (𝔼 i, I i)=r := (mean_uniform _ _).symm
  rw [mx] at ap
  have le := (le_abs_self _).trans ap
  have ind : pair (fun x y => disagree (f x) (f y))=2*r-2*r^2 := by
    have red : pair (fun x y => disagree (f x) (f y)) = mean P (fun x => mean P (fun y => disagree (f x) (f y))) := by
      simp only [P,indices,mean_uniform,pair]
    rw [red]; simp_rw [eq,mean_sub,mean_add,mean_const,mean_scale]
    have mul (x) : I x*mean P I = r*I x := mul_comm ..
    simp_rw [mul,mean_scale]; dsimp [r]; ring
  have aux : mean D.law (fun e => disagree (f (D.query e 0)) (f (D.query e 1))) =
      2*r-2*mean D.law (fun e => I (D.query e 0)*I (D.query e 1)) := by
    simp_rw [eq,mean_sub,mean_add,mean_scale,mix.uniform,mx]; ring
  rw [ind,aux]; nlinarith [mul_nonneg mix.nonnegative (sq_nonneg (r-1/2))]

def rect {q : ℕ} (F : Fin q → Fin q → Bool) (i i' j j' : Fin q) :=
  disagree (F i j ^^ F i' j) (F i j' ^^ F i' j')

theorem rect_rows {q : ℕ} (F : Fin q → Fin q → Bool) (i i' j j' : Fin q) :
    rect F i i' j j' = disagree (F i j ^^ F i j') (F i' j ^^ F i' j') := by
  unfold rect; cases F i j <;> cases F i' j <;> cases F i j' <;> cases F i' j' <;> rfl

theorem rect_ind {q : ℕ} (hq : 0 < q) (F : Fin q → Fin q → Bool) :
    rectError F = pair fun i i' => pair fun j j' => rect F i i' j j' := by
  let P := indices q hq
  have pt (i i' j j' : Fin q) :
      disagree (F i' j') (F i' j ^^ (F i j' ^^ F i j)) = rect F i i' j j' := by
    unfold rect; cases F i j <;> cases F i' j <;> cases F i j' <;> cases F i' j' <;> rfl
  have eq (g : Fin q → Fin q → ℝ) : pair g = mean P (fun i => mean P (g i)) := by simp [pair,P,indices,mean_uniform]
  unfold rectError; simp_rw [eq,pt]
  apply mean_congr; intro i _; exact mean_swap P P _

theorem cross_odd {q : ℕ} (D : Four q) (F : Fin q → Fin q → Bool) :
    mean (cross D).law (fun e => indicator (odd (fun i =>
      F (finProdFinEquiv.symm ((cross D).query e i)).1 (finProdFinEquiv.symm ((cross D).query e i)).2))) =
      mean D.law (fun a => mean D.law (fun b => indicator (odd (fun i => F (D.query a i) (D.query b i))))) := by
  simp only [cross,Equiv.symm_apply_apply]
  have eq := mean_map (joint D.law D.law) (finProdFinEquiv (m:=D.seeds) (n:=D.seeds))
    (fun e => indicator (odd (fun i => F (D.query (finProdFinEquiv.symm e).1 i) (D.query (finProdFinEquiv.symm e).2 i))))
  rw [mean_joint] at eq; simp only [Equiv.symm_apply_apply] at eq
  exact eq

theorem rect_swap {q : ℕ} (F : Fin q → Fin q → Bool) (a b : Fin 4 → Fin q) :
    rect F (a 0) (a 1) (b 0) (b 1) ≤ indicator (odd (fun i => F (a i) (b i)))+
      indicator (odd (fun i => F (a i) (b (Equiv.swap 0 1 i)))) := by
  simp only [odd,Equiv.swap_apply_left,Equiv.swap_apply_right,
    show Equiv.swap (0:Fin 4) 1 2=2 by decide,show Equiv.swap (0:Fin 4) 1 3=3 by decide,rect]
  generalize F (a 0) (b 0)=w
  generalize F (a 1) (b 1)=x
  generalize F (a 0) (b 1)=y
  generalize F (a 1) (b 0)=z
  generalize F (a 2) (b 2)=u
  generalize F (a 3) (b 3)=v
  cases w <;> cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> norm_num [indicator,disagree]

theorem transfer {q : ℕ} (hq : 0 < q) (D : Four q) (μ : ℝ) (mix : Mixing D μ) (F : Fin q → Fin q → Bool) :
    rectError F ≤ mean D.law (fun a => mean D.law (fun b =>
      rect F (D.query a 0) (D.query a 1) (D.query b 0) (D.query b 1)))+μ := by
  let P := indices q hq
  let Q := D.law
  let K := rect F
  have eq (g : Fin q → Fin q → ℝ) : pair g = mean P (fun i => mean P (g i)) := by simp [P,indices,mean_uniform,pair]
  have col (i i') : mean P (fun j => mean P (K i i' j)) ≤
      mean Q (fun b => K i i' (D.query b 0) (D.query b 1))+μ/2 := by
    have h := replace_pair hq D μ mix (fun j => F i j ^^ F i' j)
    rw [eq] at h; exact h
  have row (b : Fin D.seeds) : mean P (fun i => mean P (fun i' => K i i' (D.query b 0) (D.query b 1))) ≤
      mean Q (fun a => K (D.query a 0) (D.query a 1) (D.query b 0) (D.query b 1))+μ/2 := by
    have h := replace_pair hq D μ mix (fun i => F i (D.query b 0) ^^ F i (D.query b 1))
    rw [eq] at h; simpa only [K,rect_rows] using h
  have one := mean_mono P (fun i => mean_mono P (col i))
  simp_rw [mean_add,mean_const] at one
  have two := mean_mono Q row
  rw [mean_add,mean_const] at two
  have switch : mean P (fun i => mean P (fun i' => mean Q (fun b => K i i' (D.query b 0) (D.query b 1)))) =
      mean Q (fun b => mean P (fun i => mean P (fun i' => K i i' (D.query b 0) (D.query b 1)))) := by
    simp_rw [mean_swap P Q]
  rw [switch] at one
  rw [mean_swap Q Q (fun b a => K (D.query a 0) (D.query a 1) (D.query b 0) (D.query b 1))] at two
  rw [rect_ind hq]; simp_rw [eq]
  linarith only [one,two]

set_option maxHeartbeats 700000 in
/--
---
conclusion: Lax641446.SumRectangles.bounds
---
Within the base-sign classes the triple comparisons force too many sum tags
for the low-tag alternative. Replace the four sum-literal answers by their
fixed signs outside the remaining non-tags. Exchangeability and cancellation
give the rectangle relation for correlated pairs. Each pair replacement
uses the mixing bound on a Boolean disagreement.
-/
theorem bounds {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (Y : Fin q → Fin q → Bool → Predicate b) (base : Lax641446.FourCalibration.Laws S D L)
    (triple : Lax641446.TripleCalibration.Laws S L Y) (four : Lax641446.FourCalibration.Laws S (cross D) (sums Y))
    (μ ζ : ℝ) (μ₀ : μ ≤ 1/10^6) (ζ₀ : 0 ≤ ζ) (ζ₁ : ζ ≤ 1/10^8)
    (mix : Mixing D μ) (mixSum : Mixing (cross D) μ) (swap : Exchangeable D)
    (H : Response b) (cal : S.calibrated ζ H)
    (most : 1-tagFraction (fun i a => H (L i a)) ≤ 7*μ+208*ζ) :
    let B := fun i => H (L i false)
    let F := fun i j => H (Y i j false)
    let e := 7*μ+208*ζ
    (∀ s, 1/4 ≤ classMass B s) ∧
    (∀ s, classError B F s ≤ 2*(3*e+6*ζ)) ∧
    rectError F ≤ 2*(3*μ+52*ζ+4*e)+μ := by
  let B := fun i => H (L i false)
  let T := fun i j a => H (Y i j a)
  let F := fun i j => T i j false
  let f := fun p a => H (sums Y p a)
  let e := 7*μ+208*ζ
  let E := 3*μ+52*ζ+4*e
  have same := Lax641446.TripleCalibration.same_class S D L Y base triple H ζ e cal most (by dsimp only [e]; linarith)
  refine ⟨fun s => (same s).1,fun s => (class_error base.nonempty B T s).trans (same s).2,?_⟩
  have st := sum_tags base.nonempty B T (2*(3*e+6*ζ)) (fun s => (same s).2)
  have stEq : tagFraction f = pair (fun i j => indicator (isTag (T i j))) := by
    rw [tagFraction,uniform_cross]; simp only [f,sums,Equiv.symm_apply_apply]; rfl
  rw [← stEq] at st
  have ev := Lax641446.FourCalibration.evidence S (cross D) (sums Y) four μ ζ mixSum H cal
  have p0 : 0 ≤ tagFraction f := Finset.expect_nonneg fun i _ => ind_pos _
  have few : 1-tagFraction f ≤ e := by
    rcases Lax641446.TagDichotomy.dichotomy (cross D) f _ μ ζ p0 (by linarith) ζ₀ (by linarith) ev with low|high
    · dsimp only [e] at st; linarith
    · exact high
  have fixed := odd_fixed four.nonempty (cross D) f μ ζ mixSum ζ₀ (by linarith) ev e few
  let prod (a b : Fin 4 → Fin q) := indicator (odd (fun i => F (a i) (b i)))
  have neg : mean D.law (fun a => mean D.law (fun b => prod (D.query a) (D.query b))) ≤ E :=
    (cross_odd D F).symm.le.trans fixed
  have sw (a) : mean D.law (fun b => prod (D.query a) (fun i => D.query b (Equiv.swap 0 1 i))) =
      mean D.law (fun b => prod (D.query a) (D.query b)) := swap (prod (D.query a))
  have cor := mean_mono D.law (fun a => mean_mono D.law (fun b => rect_swap F (D.query a) (D.query b)))
  change _ ≤ mean D.law (fun a => mean D.law (fun b => prod (D.query a) (D.query b) +
    prod (D.query a) (fun i => D.query b (Equiv.swap 0 1 i)))) at cor
  simp_rw [mean_add,sw] at cor
  have tr := transfer base.nonempty D μ mix F
  change rectError F ≤ 2*E+μ; linarith only [neg,cor,tr]

end
end Lax641446Proofs.SumRectangles
