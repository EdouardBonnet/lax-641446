import Lax641446.EntropyClipping
import Lax641446Proofs.ConditionalComparisons

namespace Lax641446Proofs.EntropyClipping

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446.PrefixLaws
open Lax641446.ConditionalComparisons Lax641446.EntropyClipping
open Lax641446Proofs.PrefixLaws Lax641446Proofs.ConditionalComparisons
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

theorem slope {y x H : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hxH : x ≤ H) :
    phi x-phi y ≤ (1+Real.log H)*(x-y) := by
  rcases eq_or_lt_of_le (hy.trans hyx) with eq|hx
  · have e : y=0 := by linarith
    simp [← eq,e,phi]
  have hH := Real.log_le_log hx hxH
  have lin := mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hyx)
  rcases eq_or_lt_of_le hy with eq|pos
  · simp only [← eq,phi,Real.log_zero,mul_zero,sub_zero] at *
    linarith
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx pos)) pos.le
  rw [Real.log_div hx.ne' pos.ne',mul_sub,mul_sub,mul_div_cancel₀ _ pos.ne',mul_one] at h
  unfold phi; linarith

theorem phi_upper {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) : phi x ≤ x*Real.log c := by
  rcases eq_or_lt_of_le hx with rfl|pos
  · simp [phi]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log pos hxc) pos.le

theorem rare_term {z beta : ℝ} (hz : 0 < z) (hb : 0 < beta) (hzb : z ≤ beta) (hb1 : beta ≤ 1) :
    z*(Real.log (1/z)+1) ≤ beta*(Real.log (1/beta)+2) := by
  have hlog : 0 ≤ Real.log (1/beta) := Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa))
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hz)) hz.le
  rw [Real.log_div hb.ne' hz.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hz.ne',mul_one] at h
  rw [one_div,Real.log_inv,one_div,Real.log_inv] at *
  nlinarith [mul_le_mul_of_nonneg_right hzb hlog]

theorem rare_loss (P : Law α) {f g : α → ℝ} {z beta : ℝ}
    (hz : 0 < z) (hb : 0 < beta) (hzb : z ≤ beta) (hb1 : beta ≤ 1)
    (hf : ∀ r, 0 ≤ f r) (hcap : ∀ r, f r ≤ 1/z) (hg : ∀ r, 0 ≤ g r)
    (norm : mean P f = 1) :
    z * mean P (fun r => phi (f r)-phi (g r)) ≤ beta*(Real.log (1/beta)+2) := by
  have le : mean P (fun r => phi (f r)-phi (g r)) ≤ Real.log (1/z)+1 := by
    calc
      _ ≤ mean P (fun r => Real.log (1/z)*f r+1) := by
        apply mean_mono; intro r
        have hg' := Real.self_sub_one_le_mul_log (hg r)
        have hf' := phi_upper (hf r) (hcap r)
        unfold phi at *; linarith [hg r]
      _ = _ := by rw [mean_add,mean_scale,mean_const,norm,mul_one]
  exact (mul_le_mul_of_nonneg_left le hz.le).trans (rare_term hz hb hzb hb1)

theorem first_entropy (B : Law α) (P : Law β) (z : α → ℝ) (hz : ∀ a, 0 ≤ z a)
    (hZ : 0 < mean B z) (f g : α → β → ℝ) {beta u : ℝ} (hb : 0 < beta) (hb1 : beta ≤ 1)
    (hf : ∀ a r, 0 ≤ f a r) (cap : ∀ a r, f a r ≤ 1/z a)
    (gpos : ∀ a r, 0 ≤ g a r) (gf : ∀ a r, g a r ≤ f a r)
    (norm : ∀ a, 0 < z a → mean P (f a) = 1)
    (step : mean (posterior B z hz hZ) (fun a => mean P (fun r => f a r-g a r)) ≤ u) :
    mean (posterior B z hz hZ) (fun a => mean P (fun r => phi (f a r)-phi (g a r))) ≤
      beta*(Real.log (1/beta)+2)/mean B z+(1+Real.log (1/beta))*u := by
  let L (a : α) := mean P (fun r => phi (f a r)-phi (g a r))
  let G (a : α) := mean P (fun r => f a r-g a r)
  let D := beta*(Real.log (1/beta)+2)
  let M := 1+Real.log (1/beta)
  have hlog := Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa : 1*beta ≤ 1))
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG (a : α) : 0 ≤ G a := mean_nonneg _ (fun r => sub_nonneg.mpr (gf a r))
  have point (a : α) : z a*L a ≤ D+M*(z a*G a) := by
    rcases eq_or_lt_of_le (hz a) with eq|pos
    · simp [← eq,hD]
    by_cases sm : z a ≤ beta
    · exact (rare_loss P pos hb sm hb1 (hf a) (cap a) (gpos a) (norm a pos)).trans
        (le_add_of_nonneg_right (mul_nonneg hM (mul_nonneg pos.le (hG a))))
    have cap' (r : β) : f a r ≤ 1/beta := (cap a r).trans (one_div_le_one_div_of_le hb (le_of_not_ge sm))
    have reg : L a ≤ M*G a := by
      rw [← mean_scale]; exact mean_mono P fun r => slope (gpos a r) (gf a r) (cap' r)
    nlinarith [mul_le_mul_of_nonneg_left reg pos.le]
  have avg := mean_mono B point
  rw [mean_add,mean_const,mean_scale] at avg
  change mean (posterior B z hz hZ) L ≤ D/mean B z+M*u
  rw [mean_posterior]
  change mean (posterior B z hz hZ) G ≤ u at step
  rw [mean_posterior] at step
  apply (div_le_iff₀ hZ).mpr
  rw [add_mul,div_mul_cancel₀ _ hZ.ne']
  nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hZ).mp step) hM]

theorem top_cap {b : ℕ} {S : Primitive b} (T : Anchor S) (f : Predicate b → ℝ)
    (pos : ∀ r, 0 ≤ f r) (avg : mean (mixture S) f ≤ 1) : f unitPred ≤ 1/S.mix.weight T.top := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun s => S.mix.weight s * mean (S.law s) f)
    (fun s _ => mul_nonneg (S.mix.nonnegative _) (mean_nonneg _ pos)) (Finset.mem_univ T.top)
  change S.mix.weight T.top * mean (S.law T.top) f ≤ mean S.mix (fun s => mean (S.law s) f) at h
  rw [T.law,mean_certain,← mean_mixture] at h
  exact (le_div_iff₀ (S.positive T.top)).mpr (by rw [mul_comm]; exact h.trans avg)

theorem avg_sub (P : Law α) (Q : Law β) (f g : α → β → ℝ) :
    mean P (fun a => mean Q (fun r => f a r - g a r)) =
      mean P (fun a => mean Q (f a)) - mean P (fun a => mean Q (g a)) := by
  simp only [mean_sub]

theorem avg_scale (P : Law α) (Q : Law β) (c : ℝ) (f : α → β → ℝ) :
    mean P (fun a => mean Q (fun r => c*f a r)) = c*mean P (fun a => mean Q (f a)) := by
  simp only [mean_scale]

theorem defect_identity {A y : ℝ} (pos : 0 < A) : defect A y = Real.log A*y-phi y := by
  by_cases hy : y=0
  · simp [hy,defect,phi]
  unfold defect phi; rw [Real.log_div pos.ne' hy]; ring

set_option maxHeartbeats 1100000 in
/--
---
conclusion: Lax641446.EntropyClipping.profile
---
Clip the success-conditioned density at its value on true, and then at the
honest reciprocal. The complement of the rare-prefix event admits a uniform
upper slope for the entropy loss. The remaining prefixes have posterior
weight proportional to their likelihood, even when their atoms are tiny.
-/
theorem profile {b : ℕ} (M : Tests b) (D : Window M) (v : ℝ) (W : Response b)
    (accepts : M.accepts v W) (rates : Rates M D W) : Nonempty (Profile M.system M.tolerance) := by
  let S := M.system
  let P := mixture S
  let B := productLaw P D.j
  let z := success P W (D.m+1)
  let Z := normalizer P W D.j D.m
  have hZ : 0 < Z := D.lowerZ_pos.trans_le rates.normalizes
  let Q := conditioned P W D.j D.m hZ
  let f := density P W D.m
  let w := S.mix.weight D.anchor.top
  let H := 1/w
  let A := 1/S.honest
  let u := M.error/(M.lower*M.p)
  let g (a r : Predicate b) := min (f a r) (f a unitPred)
  let y (a r : Predicate b) := min (g a r) A
  have hw : 0 < w := S.positive _
  have hA : 0 < A := one_div_pos.mpr M.honest_pos
  have oneA : 1 ≤ A := (le_div_iff₀ M.honest_pos).mpr (by simpa using D.honest_le)
  have oneH : 1 ≤ H := by
    apply (le_div_iff₀ hw).mpr; rw [one_mul]
    exact (Finset.single_le_sum (s:=Finset.univ) (f:=S.mix.weight) (fun i _ => S.mix.nonnegative i)
      (Finset.mem_univ D.anchor.top)).trans_eq S.mix.total
  have pos (a r) : 0 ≤ f a r := (density_bounds P W D.m a r).1
  have cap (a r) : f a r ≤ 1/z a := (density_bounds P W D.m a r).2
  have norm (a) (hz : 0 < z a) : mean P (f a) = 1 := Lax641446.PrefixLaws.density_normalized P W D.m a hz
  have normle (a) : mean P (f a) ≤ 1 := by
    rcases eq_or_lt_of_le (success_nonnegative P W (D.m+1) a) with zero|positive
    · have hzero (r) : f a r = 0 := by dsimp [f,density]; rw [← zero,div_zero]
      rw [show f a = fun _ => 0 from funext hzero,mean_const]; norm_num
    · exact (norm a positive).le
  have topcap (a) : f a unitPred ≤ H := top_cap D.anchor (f a) (pos a) (normle a)
  have gpos (a r) : 0 ≤ g a r := le_min (pos a r) (pos a unitPred)
  have ypos (a r) : 0 ≤ y a r := le_min (gpos a r) hA.le
  have gf (a r) : g a r ≤ f a r := min_le_left ..
  have yg (a r) : y a r ≤ g a r := min_le_left ..
  have gtop (a r) : g a r ≤ f a unitPred := min_le_right ..
  have fst : mean Q (fun a => mean P (fun r => f a r-g a r)) ≤ u := by
    have h (a r) : f a r-g a r = max (f a r-f a unitPred) 0 := by
      dsimp only [g]
      by_cases le : f a r ≤ f a unitPred
      · rw [min_eq_left le,sub_self,max_eq_right (sub_nonpos.mpr le)]
      · rw [min_eq_right (le_of_not_ge le),max_eq_left (sub_nonneg.mpr (le_of_not_ge le))]
    simp_rw [h]
    exact Lax641446.ConditionalComparisons.first_clip_bound M D.anchor D.length v W accepts hZ
  have topdev : mean Q (fun a => |f a unitPred-A|) ≤ D.rate/w := by
    have ht := rates.types D.anchor.top
    change mean Q (fun a => |w * mean (S.law D.anchor.top) (f a) - w*A*S.target D.anchor.top|) ≤ D.rate at ht
    have htLaw : S.law D.anchor.top = certain unitPred := D.anchor.law
    have htTarget : S.target D.anchor.top = 1 := D.anchor.target
    simp only [htLaw,mean_certain,htTarget,mul_one,← mul_sub,abs_mul,abs_of_pos hw,mean_scale] at ht
    exact (le_div_iff₀ hw).mpr (by rw [mul_comm]; exact ht)
  have snd : mean Q (fun a => mean P (fun r => g a r-y a r)) ≤ D.rate/w := by
    refine le_trans (mean_mono Q fun a => ?_) topdev
    calc
      _ ≤ mean P (fun _ => |f a unitPred-A|) := by
        apply mean_mono; intro r
        by_cases h : g a r ≤ A
        · simp [y,min_eq_left h,abs_nonneg]
        · rw [show y a r = A from min_eq_right (le_of_not_ge h)]
          exact (sub_le_sub_right (gtop a r) _).trans (le_abs_self _)
      _ = _ := mean_const _ _
  let β := D.beta
  let loss := stepLoss u D.rate w
  let ent := entropyLoss D.shortfall β D.lowerZ u H D.rate w
  have massBound : mean Q (fun a => mean P (fun r => f a r-y a r)) ≤ loss := by
    rw [avg_sub] at fst snd ⊢
    dsimp [loss,stepLoss]; linarith
  have ec1 : mean Q (fun a => mean P (fun r => phi (f a r)-phi (g a r))) ≤
      β*(Real.log (1/β)+2)/Z+(1+Real.log (1/β))*u :=
    first_entropy B P z (success_nonnegative P W (D.m+1)) hZ f g D.beta_pos D.beta_le
      pos cap gpos gf norm fst
  have hlogH := Real.log_nonneg oneH
  have ec2 : mean Q (fun a => mean P (fun r => phi (g a r)-phi (y a r))) ≤
      (1+Real.log H)*(D.rate/w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left snd (by linarith : 0 ≤ 1+Real.log H))
    rw [← avg_scale]
    exact mean_mono Q fun a => mean_mono P fun r => slope (ypos a r) (yg a r) ((gtop a r).trans (topcap a))
  have capMass : mean Q (fun a => mean P (y a)) ≤ 1 := by
    have le := mean_mono Q (fun a => (mean_mono P (fun r => (yg a r).trans (gf a r))).trans (normle a))
    simpa only [mean_const] using le
  have entBound : mean Q (fun a => mean P (fun r => defect A (y a r))) ≤ ent := by
    have lower := rates.entropy
    change Real.log A - D.shortfall ≤ mean Q (fun a => mean P (fun r => phi (f a r))) at lower
    have hlog := Real.log_nonneg ((le_div_iff₀ D.beta_pos).mpr (by simpa using D.beta_le))
    have num : 0 ≤ β*(Real.log (1/β)+2) := mul_nonneg D.beta_pos.le (by linarith)
    have denominator := div_le_div_of_nonneg_left num D.lowerZ_pos rates.normalizes
    change β*(Real.log (1/β)+2)/Z ≤ β*(Real.log (1/β)+2)/D.lowerZ at denominator
    simp_rw [defect_identity hA]; rw [avg_sub,avg_scale]
    rw [avg_sub] at ec1 ec2
    dsimp only [ent,entropyLoss]
    linarith [mul_le_mul_of_nonneg_left capMass (Real.log_nonneg oneA)]
  let e := Fintype.equivFin (Predicate b)
  let mapped := mapLaw Q e
  have transfer (F : Predicate b → ℝ) :
      mean mapped (fun d => F (e.symm d)) = mean Q F := by simp only [mapped,mean_map,Equiv.symm_apply_apply]
  refine ⟨{ prefixes := Fintype.card (Predicate b), prefixLaw := mapped, A := A, positive := hA,
            density := fun d => f (e.symm d), clipped := fun d => y (e.symm d),
            range := fun d r => ⟨ypos _ _,(yg _ _).trans (gf _ _), min_le_right ..⟩,
            loss := loss, entropy := ent, rate := D.rate, order := u,
            clipping_loss := ?_, entropy_defect := ?_, types := ?_, comparisons := ?_, small := D.small }⟩
  · simp_rw [← mean_mixture]
    exact (transfer (fun a => mean P (fun r => f a r-y a r))).le.trans massBound
  · simp_rw [← mean_mixture]
    exact (transfer (fun a => mean P (fun r => defect A (y a r)))).le.trans entBound
  · intro s
    exact (transfer _).le.trans (rates.types s)
  · intro k
    exact (transfer _).le.trans (Lax641446.ConditionalComparisons.comparison_bound M D.length v W accepts hZ k)

end
end Lax641446Proofs.EntropyClipping
