import Lax641446.TripleCalibration
import Lax641446Proofs.FourCalibration

namespace Lax641446Proofs.TripleCalibration

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446.PrefixLaws
open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446.TripleCalibration Lax641446.SignedRectangles
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open scoped Classical BigOperators
noncomputable section

theorem triple_constants {b q : ℕ} (S : Primitive b) (L : Fin q → Bool → Predicate b)
    (Y : Fin q → Fin q → Bool → Predicate b) (T : Lax641446.TripleCalibration.Laws S L Y)
    (H : Response b) (ζ : ℝ) (cal : S.calibrated ζ H) (sg : Bool) :
    1/4-4*ζ ≤ mean (draws q T.nonempty) (fun x => indicator (decide (∀ i, H (choose L Y sg i x)=sg))) := by
  let P := draws q T.nonempty
  let V (x : Sample q) := H (hit L Y sg x)
  let f (x : Sample q) (i : Fin 3) := H (choose L Y sg i x)
  let B (i : Fin 3) (x : Sample q) := indicator (if sg then V x && !(f x i) else f x i && !(V x))
  have fail (i : Fin 3) : mean P (B i) ≤ ζ := by
    have le := (cal.2 (T.via sg i)).le
    change mean (S.pair (T.via sg i)) (fun e => indicator (H e.1 && !(H e.2))) ≤ _ at le
    rw [T.pairLaw,mean_map] at le
    cases sg <;> exact le
  have matching : 1/4-ζ ≤ mean P (fun x => indicator (decide (V x=sg))) := by
    have le := cal.1 (T.eventType sg)
    change |mean (S.law (T.eventType sg)) (fun r => indicator (H r))-S.target (T.eventType sg)| < ζ at le
    rw [T.eventLaw,mean_map,T.eventTarget] at le
    change |mean P (fun x => indicator (V x))-(if sg then 1/4 else 3/4)| < ζ at le
    cases sg with
    | false =>
      have point (x) : indicator (decide (V x=false)) = 1-indicator (V x) := by cases V x <;> norm_num [indicator]
      simp only [point,mean_sub,mean_const]; simp only [Bool.false_eq_true,ite_false] at le
      linarith [(abs_lt.mp le).2]
    | true =>
      have point (x) : indicator (decide (V x=true)) = indicator (V x) := by cases V x <;> rfl
      simp only [point]; simp only [ite_true] at le; linarith [(abs_lt.mp le).1]
  have le := mean_mono P (fun x => all_or_bad (q:=sg) (V x) (f x))
  change _ ≤ mean P (fun x => indicator (decide (∀ i, f x i=sg)) + ∑ i, B i x) at le
  rw [mean_add,Lax641446Proofs.ConditionalTypes.mean_univ] at le
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fail i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
  change _ ≤ mean P (fun x => indicator (decide (∀ i, f x i=sg)))
  linarith

theorem bit_complete (f : Bool → Bool) (a : Bool) (h : isTag f = true) : f a=f false := by
  have eq : f false=f true := by simpa [isTag] using h
  cases a <;> simp [eq]

theorem base_bias (f : Bool → Bool) : |signed (f false)-bias f| = 1-indicator (isTag f) := by
  cases a : f false <;> cases b : f true <;> norm_num [bias,signed,isTag,indicator,a,b]

theorem summed_target (sg : Bool) (g : Bool → ℝ) :
    (𝔼 a : Bool, 𝔼 b : Bool, g (if sg then a ^^ b else !(a ^^ b))) = 𝔼 a, g a := by
  simp_rw [bool_expect]
  cases sg <;> simp <;> ring

theorem draw_mean {q : ℕ} (hq : 0 < q) (g : Sample q → ℝ) :
    mean (draws q hq) g = 𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, g ((i,j),(a,b)) := by
  simp only [draws,mean_joint,indices,mean_uniform]

theorem both_mean {q : ℕ} (B : Fin q → Bool) (sg : Bool) (hq : 0 < q) :
    pair (fun i j => indicator (decide (B i=sg ∧ B j=sg))) = (classMass B sg)^2 := by
  let P := indices q hq
  let c (i) : ℝ := if B i=sg then 1 else 0
  have e (i j) : indicator (decide (B i=sg ∧ B j=sg)) = c i*c j := by
    by_cases a : B i=sg <;> by_cases b : B j=sg <;> simp [indicator,c,a,b]
  have eq : mean P (fun i => mean P (fun j => c i*c j)) = (mean P c)^2 := by
    simp_rw [mean_scale]; rw [show (fun i => c i * mean P c) = (fun i => mean P c*c i) from funext fun i => mul_comm ..,mean_scale]; ring
  simpa only [pair,e,classMass,P,indices,mean_uniform,c] using eq

theorem tag_subset (s : Bool) (f g : Bool → Bool) (a b z : Bool) :
    indicator (decide (f a=s ∧ g b=s ∧ z=s)) ≤
      indicator (decide (f false=s ∧ g false=s ∧ z=s))+
        (1-indicator (isTag f))+(1-indicator (isTag g)) := by
  cases hf : isTag f <;> cases hg : isTag g
  · have hi : indicator (decide (f a=s ∧ g b=s ∧ z=s)) ≤ 1 := by unfold indicator; split <;> norm_num
    simp only [indicator,hf,hg,Bool.false_eq_true,ite_false] at *; split <;> split <;> norm_num
  · simp only [indicator,Bool.false_eq_true,ite_false,ite_true]; split <;> split <;> norm_num
  · simp only [indicator,Bool.false_eq_true,ite_false,ite_true]; split <;> split <;> norm_num
  · rw [bit_complete f a hf,bit_complete g b hg]; simp [indicator]

theorem class_point (bi bj s : Bool) (f : Bool → Bool) :
    indicator (decide (bi=s ∧ bj=s ∧ ∃ a, f a≠s)) ≤
      2*(indicator (decide (bi=s ∧ bj=s))-(𝔼 a : Bool, indicator (decide (bi=s ∧ bj=s ∧ f a=s)))) := by
  rw [bool_expect]; cases s <;> cases bi <;> cases bj <;> cases e : f false <;> cases h : f true <;>
    norm_num [indicator,Bool.exists_bool,e,h]

set_option maxHeartbeats 500000 in
/--
---
conclusion: Lax641446.TripleCalibration.same_class
---
When both base questions are tags, their answers equal their base signs for
all targets. The sum target is uniform for either parity. Subtract the
constant-vector lower bound from the mass of the corresponding base class
squared. A sum-literal pair with either wrong answer contributes at least
one half to this deficit.
-/
theorem same_class {b q : ℕ} (S : Primitive b) (D : Four q) (L : Fin q → Bool → Predicate b)
    (Y : Fin q → Fin q → Bool → Predicate b) (base : Lax641446.FourCalibration.Laws S D L)
    (T : Lax641446.TripleCalibration.Laws S L Y) (H : Response b) (ζ e : ℝ) (cal : S.calibrated ζ H)
    (most : 1-tagFraction (fun i a => H (L i a)) ≤ e) (small : e+2*ζ ≤ 1/2) (sg : Bool) :
    let B := fun i => H (L i false)
    let F := fun i j a => H (Y i j a)
    1/4 ≤ classMass B sg ∧ classMiss B F sg ≤ 2*(3*e+6*ζ) := by
  let _ : Nonempty (Fin q) := ⟨⟨0,T.nonempty⟩⟩
  let P := indices q T.nonempty
  let f (i a) := H (L i a)
  let B (i) := f i false
  let F (i j a) := H (Y i j a)
  let r := classMass B sg
  let δ := tagFraction f
  let N (i) := 1-indicator (isTag (f i))
  let good (i j : Fin q) (z : Bool) := indicator (decide (B i=sg ∧ B j=sg ∧ F i j z=sg))
  let G := pair (fun i j => 𝔼 a, good i j a)
  have xu (g : Fin q → ℝ) : mean P g=𝔼 i, g i := mean_uniform _ _
  have dn : mean P N=1-δ := by dsimp only [N]; rw [mean_sub,mean_const,xu]; rfl
  have biasSmall : |mean P (fun i => signed (B i))| ≤ 2*ζ+e := by
    let b0 (i) := bias (f i)
    have bound := Lax641446Proofs.ConditionalTypes.abs_mean P (fun i => signed (B i)-b0 i)
    rw [mean_sub] at bound
    have point (i) : |signed (B i)-b0 i|=N i := base_bias (f i)
    simp only [point,dn] at bound
    have le := literal_mean S D L base ζ H cal
    change |𝔼 i, b0 i| ≤ 2*ζ at le
    rw [← xu] at le
    have tri := abs_sub_le (mean P (fun i => signed (B i))) (mean P b0) 0
    simp only [sub_zero] at tri; linarith only [tri,le,bound,most]
  have class_bias : |2*r-1| ≤ 2*ζ+e := by
    let c (i) : ℝ := if B i=sg then 1 else 0
    have rv : mean P c = r := xu c
    have point (i) : 2*c i-1 = signed sg * signed (B i) := by
      dsimp [c]; cases sg <;> cases B i <;> norm_num [signed]
    have eq := congrArg (mean P) (funext point)
    rw [mean_sub,mean_scale,mean_const,rv,mean_scale] at eq
    rw [eq,abs_mul,show |signed sg|=1 by cases sg <;> norm_num [signed],one_mul]
    exact biasSmall
  have rbound : 1/4 ≤ r := by linarith [(abs_le.mp class_bias).1]
  have rmax : r^2 ≤ 1/4+(e+2*ζ) := by
    have upper : r ≤ 1 := by
      change (𝔼 i, if B i=sg then (1:ℝ) else 0) ≤ 1
      rw [← xu]; exact (mean_mono P (g:=fun _=>1) (fun i => by split <;> norm_num)).trans_eq (mean_const _ _)
    have pos : 0 ≤ 2*ζ+e := (abs_nonneg _).trans class_bias
    nlinarith only [rbound,(abs_le.mp class_bias).2,pos,upper,
      mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr (show 1/2 - (2*ζ+e)/2 ≤ r by linarith [(abs_le.mp class_bias).1])),
      mul_nonneg (sub_nonneg.mpr upper) pos,
      mul_nonneg (show 0 ≤ (2*ζ+e)/2+1/2-r by linarith [(abs_le.mp class_bias).2]) (show 0 ≤ r+1/2 by linarith)]
  have success := triple_constants S L Y T H ζ cal sg
  let X := draws q T.nonempty
  let z (x : Sample q) := if sg then x.2.1 ^^ x.2.2 else !(x.2.1 ^^ x.2.2)
  have point (x : Sample q) : indicator (decide (∀ i, H (choose L Y sg i x)=sg)) ≤
      good x.1.1 x.1.2 (z x)+N x.1.1+N x.1.2 := by
    let a := if sg then x.2.1 else !x.2.1
    let d := if sg then x.2.2 else !x.2.2
    have eq : (∀ i, H (choose L Y sg i x)=sg) ↔ f x.1.1 a=sg ∧ f x.1.2 d=sg ∧ F x.1.1 x.1.2 (z x)=sg := by
      rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]; simp
      rfl
    have db : decide (∀ i, H (choose L Y sg i x)=sg) = decide (f x.1.1 a=sg ∧ f x.1.2 d=sg ∧ F x.1.1 x.1.2 (z x)=sg) := by simp only [eq]
    rw [db]; exact tag_subset sg _ _ _ _ _
  have av := mean_mono X point
  rw [mean_add,mean_add] at av
  have gavg : mean X (fun x => good x.1.1 x.1.2 (z x))=G := by
    rw [draw_mean]; simp only [z,summed_target]; rfl
  have n1 : mean X (fun x => N x.1.1)=1-δ := by rw [draw_mean]; simp only [Fintype.expect_const]; rw [← xu,dn]
  have n2 : mean X (fun x => N x.1.2)=1-δ := by rw [draw_mean]; simp only [Fintype.expect_const]; rw [← xu,dn]
  rw [gavg,n1,n2] at av
  have gmin : 1/4-4*ζ-2*e ≤ G := by linarith only [success.trans av,most]
  have ce := mean_mono P (fun i => mean_mono P (fun j => class_point (B i) (B j) sg (F i j)))
  simp_rw [mean_scale,mean_sub] at ce
  rw [xu,xu,xu] at ce
  simp_rw [xu] at ce
  change classMiss B F sg ≤ 2*(pair (fun i j => indicator (decide (B i=sg ∧ B j=sg)))-G) at ce
  rw [both_mean B sg T.nonempty] at ce
  exact ⟨rbound,by change classMiss B F sg ≤ _; linarith only [ce,rmax,gmin]⟩

end
end Lax641446Proofs.TripleCalibration
