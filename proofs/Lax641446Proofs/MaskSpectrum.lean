import Lax641446.MaskSpectrum
import Lax641446Proofs.ConditionalTypes
import Lax641446Proofs.FourCalibration
import Mathlib.Tactic

namespace Lax641446Proofs.MaskSpectrum
open Lax641446.MaskedParity Lax641446.MaskSpectrum Lax641446.MaskMixing
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FourCalibration
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open scoped Classical BigOperators
noncomputable section

abbrev Triple (K : Type) := Fin 3 ↪ K
abbrev Extra {K : Type} (t : Triple K) := {d : K // d ∉ Set.range t}
def extend {K : Type} (t : Triple K) (d : Extra t) : Times K := (Equiv.embeddingFinSucc 3 K).symm ⟨t,d⟩
abbrev kept {A : Type} [Fintype A] [DecidableEq A] (u v : A) := (Finset.univ.erase u).erase v

theorem allowed {K : Type} (t : Triple K) (d : K) :
    d ∉ Set.range t ↔ d ≠ t 0 ∧ d ≠ t 1 ∧ d ≠ t 2 := by
  simp only [Set.mem_range,not_exists,Fin.forall_fin_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Fin.forall_fin_zero,and_true]; tauto

theorem actual_ratio {K : Type} [Field K] [CharP K 2] (t : Triple K) (d : Extra t) :
    ((multiplier (extend t d) : Kˣ):K)=maskRatio (t 0) (t 1) (t 2) d.1 := by
  let s := extend t d
  have s0 : s 0=d.1 := rfl
  have s1 : s 1=t 0 := rfl
  have s2 : s 2=t 1 := rfl
  have s3 : s 3=t 2 := rfl
  have first : (Finset.univ.erase (1:Fin 4))={0,2,3} := by decide
  have second : (Finset.univ.erase (2:Fin 4))={0,1,3} := by decide
  have a : (weight s 1:K)=lagrangeWeight (t 0) (t 1) (t 2) d.1 := by
    simp only [weight,Units.val_inv_eq_inv_val,Units.val_mk0,denominator,first]
    simp [s0,s1,s2,s3,lagrangeWeight]; ring
  have b : (weight s 2:K)=lagrangeWeight (t 1) (t 0) (t 2) d.1 := by
    simp only [weight,Units.val_inv_eq_inv_val,Units.val_mk0,denominator,second]
    simp [s0,s1,s2,s3,lagrangeWeight]; ring
  rw [multiplier,Units.val_div_eq_div_val]
  change (weight s 1:K)/(weight s 2:K) = _
  rw [a,b]
  exact Lax641446.MaskMixing.weight_ratio (t.injective.ne (by decide)) (t.injective.ne (by decide))
    (fun he => d.2 ⟨0,he⟩)

theorem choices {K : Type} [Field K] [Fintype K] [CharP K 2] (t : Triple K) :
    ∃ u v : Kˣ, u ≠ v ∧ ∃ E : Extra t ≃ ↥(kept u v), ∀ d, (E d).1=multiplier (extend t d) := by
  let k := (t 1-t 2)/(t 0-t 2)
  obtain ⟨hk,ne,bij⟩ := Lax641446.MaskMixing.ratio_bijection
    (t.injective.ne (by decide : (0:Fin 3)≠1))
    (t.injective.ne (by decide : (0:Fin 3)≠2)) (t.injective.ne (by decide : (1:Fin 3)≠2))
  let u := Units.mk0 k hk
  let v := u^2
  have uv : u ≠ v := fun h => ne (congrArg (fun x : Kˣ => (x:K)) h)
  have value (d : Extra t) := actual_ratio t d
  let F (d : Extra t) : ↥(kept u v) := ⟨multiplier (extend t d),by
    have ok := bij.1 ((allowed t d).mp d.2)
    have nu : multiplier (extend t d) ≠ u :=
      fun e => ok.2.1 ((value d).symm.trans (congrArg (fun x : Kˣ => (x:K)) e))
    have nv : multiplier (extend t d) ≠ v :=
      fun e => ok.2.2 ((value d).symm.trans (congrArg (fun x : Kˣ => (x:K)) e))
    simp [kept,nu,nv]⟩
  have inj : Function.Injective F := by
    intro x y e; apply Subtype.ext; apply bij.2.1 ((allowed t x).mp x.2) ((allowed t y).mp y.2)
    exact (value x).symm.trans ((congrArg (fun a : ↥(kept u v) => (a.1:K)) e).trans (value y))
  have surj : Function.Surjective F := by
    intro y
    have yn := Finset.mem_erase.mp y.2
    have yn' := Finset.mem_erase.mp yn.2
    have nu : (y.1:K) ≠ k := fun e => yn'.1 (Units.ext e)
    have nv : (y.1:K) ≠ k^2 := fun e => yn.1 (Units.ext e)
    obtain ⟨d,ok,hit⟩ := bij.2.2 ⟨Units.ne_zero _,nu,nv⟩
    let x : Extra t := ⟨d,(allowed t d).mpr ok⟩
    exact ⟨x,Subtype.ext (Units.ext ((value x).trans hit))⟩
  exact ⟨u,v,uv,Equiv.ofBijective F ⟨inj,surj⟩,fun _ => rfl⟩

theorem mean_translate {A : Type} [Group A] [Fintype A] (g : A → ℝ) (r : A) :
    (𝔼 m, g (m*r)) = 𝔼 m, g m := Fintype.expect_equiv (Equiv.mulRight r) _ _ (fun _ => rfl)

theorem zero_total {A : Type} [Group A] [Fintype A] (g : A → ℝ) (center : (𝔼 m, g m)=0) :
    ∑ r, correlation g r=0 := by
  have base : ∑ m, g m=0 := by
    rw [Fintype.expect_eq_sum_div_card] at center
    exact (div_eq_zero_iff.mp center).resolve_right (by exact_mod_cast Fintype.card_ne_zero)
  have row (m : A) : ∑ r, g (m*r)=0 :=
    (Equiv.sum_comp (Equiv.mulLeft m) g).trans base
  simp only [correlation,Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  rw [Finset.sum_comm]; simp only [← Finset.mul_sum,row,mul_zero,Finset.sum_const_zero,zero_div]

theorem bounded {A : Type} [Group A] [Fintype A] (g : A → ℝ) (r : A) :
    |correlation g r| ≤ 𝔼 m, (g m)^2 := by
  let P := uniform A inferInstance
  have point (m : A) : |g m*g (m*r)| ≤ (1/2)*((g m)^2+(g (m*r))^2) := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|g m|-|g (m*r)|),sq_abs (g m),sq_abs (g (m*r))]
  have est := (Lax641446Proofs.ConditionalTypes.abs_mean P (fun m => g m*g (m*r))).trans (mean_mono P point)
  rw [mean_scale,mean_add] at est
  simp only [P,mean_uniform] at est
  rw [mean_translate (fun m => (g m)^2) r] at est
  unfold correlation; linarith only [est]

theorem remove_two {A : Type} [Group A] [Fintype A] [DecidableEq A] (g : A → ℝ) (center : (𝔼 m, g m)=0)
    (u v : A) (ne : u ≠ v) :
    |∑ r ∈ kept u v, correlation g r| ≤ 2*(𝔼 m, (g m)^2) := by
  have first := Finset.sum_erase_add Finset.univ (correlation g) (Finset.mem_univ u)
  have second := Finset.sum_erase_add (Finset.univ.erase u) (correlation g) (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ v⟩)
  have eq : (∑ r ∈ kept u v, correlation g r) = -(correlation g u+correlation g v) := by
    dsimp [kept]; linarith only [zero_total g center,first,second]
  rw [eq,abs_neg]
  linarith only [abs_add_le (correlation g u) (correlation g v),bounded g u,bounded g v]

theorem large {K : Type} [Field K] [Fintype K] (enough : Nonempty (Times K)) : 2 < Fintype.card Kˣ := by
  obtain ⟨t⟩ := enough
  have four := Fintype.card_le_of_embedding t
  rw [Fintype.card_fin] at four
  rw [Fintype.card_units]; omega

theorem fiber {K : Type} [Field K] [Fintype K] [CharP K 2] (enough : Nonempty (Times K))
    (g : Kˣ → ℝ) (center : (𝔼 m, g m)=0) (t : Triple K) :
    |∑ d : Extra t, correlation g (multiplier (extend t d))| ≤
      (Fintype.card (Extra t):ℝ) * ((2/((Fintype.card Kˣ:ℝ)-2))*(𝔼 m, (g m)^2)) := by
  obtain ⟨u,v,ne,E,eq⟩ := choices t
  let H := correlation g
  have card : Fintype.card (Extra t)=Fintype.card Kˣ-2 := by
    rw [Fintype.card_congr E,Fintype.card_coe]
    change ((Finset.univ.erase u).erase v).card = _
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ]; omega
  have realCard : (Fintype.card (Extra t):ℝ)=(Fintype.card Kˣ:ℝ)-2 := by
    rw [card,Nat.cast_sub (large enough).le]; norm_num
  have nonzero : (Fintype.card Kˣ:ℝ)-2 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast large enough))
  have sum : (∑ d, H (multiplier (extend t d))) = ∑ a ∈ kept u v, H a := by
    calc
      _ = ∑ d, H (E d).1 := Finset.sum_congr rfl (fun d _ => congrArg H (eq d).symm)
      _ = ∑ a : ↥(kept u v), H a.1 := Equiv.sum_comp E (fun a => H a.1)
      _ = _ := Finset.sum_coe_sort _ _
  rw [sum,realCard]
  apply (remove_two g center u v ne).trans_eq
  field_simp

/--
---
conclusion: Lax641446.MaskSpectrum.masked
---
For any ordered triple of distinct times the fourth time is in bijection with all
nonzero multipliers but two. The full multiplier sum cancels at mean zero, whereas
each omitted self-correlation is bounded by the second moment. Summing the resulting
inequality over the triples bounds the correlation of the actual time sampler.
-/
theorem masked {K : Type} [Field K] [Fintype K] [CharP K 2] (enough : Nonempty (Times K))
    (g : Kˣ → ℝ) (center : (𝔼 m, g m)=0) :
    |𝔼 t : Times K, correlation g (multiplier t)| ≤
      (2/((Fintype.card Kˣ:ℝ)-2))*(𝔼 m, (g m)^2) := by
  let := enough
  let B := (2/((Fintype.card Kˣ:ℝ)-2))*(𝔼 m, (g m)^2)
  let E := Equiv.embeddingFinSucc 3 K
  have card : (Fintype.card (Times K):ℝ) = ∑ t : Triple K, (Fintype.card (Extra t):ℝ) := by
    exact_mod_cast (Fintype.card_congr E).trans Fintype.card_sigma
  have sum : (∑ t : Times K, correlation g (multiplier t)) =
      ∑ t : Triple K, ∑ d : Extra t, correlation g (multiplier (extend t d)) := by
    rw [← Equiv.sum_comp E.symm (fun t => correlation g (multiplier t)),Fintype.sum_sigma]; rfl
  rw [Fintype.expect_eq_sum_div_card,abs_div,abs_of_nonneg (show 0 ≤ (Fintype.card (Times K):ℝ) by positivity),
    div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=Times K)),sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => fiber enough g center t)
  rw [← Finset.sum_mul,← card] at total
  exact total.trans_eq (mul_comm ..)

end
end Lax641446Proofs.MaskSpectrum
