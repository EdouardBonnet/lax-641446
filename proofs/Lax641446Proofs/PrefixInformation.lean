import Lax641446.PrefixInformation
import Lax641446Proofs.EntropyClipping
import Lax641446Proofs.PrefixShortening

namespace Lax641446Proofs.PrefixInformation

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446.PrefixLaws
open Lax641446.ConditionalComparisons Lax641446.PrefixShortening Lax641446.EntropyClipping Lax641446.PrefixInformation
open Lax641446Proofs.PrefixLaws Lax641446Proofs.ConditionalComparisons
open Lax641446Proofs.PrefixShortening Lax641446Proofs.EntropyClipping
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α]

theorem density_entropy (P : Law α) (u : α → ℝ) (pos : ∀ r, 0 ≤ u r) :
    let z := mean P u
    z*mean P (fun r => phi (u r/z)) = mean P (fun r => phi (u r))-phi z := by
  let z := mean P u
  have nz : 0 ≤ z := mean_nonneg P pos
  change z*mean P (fun r => phi (u r/z)) = mean P (fun r => phi (u r))-phi z
  rw [← mean_scale]
  rcases eq_or_lt_of_le nz with zero|positive
  · have hz : z=0 := zero.symm
    have ez : mean P (fun r => phi (u r)) = 0 := by
      rw [← mean_const P 0]
      apply mean_congr; intro r hr
      rw [mean_zero_of_nonneg P pos hz r hr]; simp [phi]
    rw [ez,hz]; simp [phi]
  · have point (r) : z*phi (u r/z) = phi (u r)-Real.log z*u r := by
      rcases eq_or_lt_of_le (pos r) with zero|hu
      · simp [← zero,phi]
      unfold phi; rw [Real.log_div hu.ne' positive.ne',← mul_assoc,mul_div_cancel₀ _ positive.ne']; ring
    simp_rw [point]; rw [mean_sub,mean_scale]; change _ - Real.log z*z = _ - z*Real.log z; ring

/--
---
conclusion: Lax641446.PrefixInformation.chain
---
Subtract the entropy of the prefix likelihood from that of the prefix with
one extra coordinate. Weighting the conditional density by its likelihood
gives this difference exactly, including prefixes of posterior mass zero.
-/
theorem chain {b j m : ℕ} (P : Law (Predicate b)) (W : Response b) (pos : 0 < normalizer P W j m) :
    mean (conditioned P W j m pos) (fun a => mean P (fun r => phi (density P W m a r))) =
      (potential P W (j+1) m-potential P W j (m+1))/normalizer P W j m := by
  let z := success P W (m+1)
  let F (a) := mean P (fun r => phi (density P W m a r))
  have point (a) : z a*F a = mean P (fun r => phi (success P W m (meet a r)))-phi (z a) :=
    density_entropy P _ (fun _ => success_nonnegative ..)
  change mean (conditioned P W j m pos) F = _
  rw [show mean (conditioned P W j m pos) F = mean (productLaw P j) (fun a => z a*F a)/normalizer P W j m from
    mean_posterior _ z (success_nonnegative P W _) pos F]
  simp only [point,mean_sub]
  rw [append_sample P j (fun a => phi (success P W m a))]; rfl

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x*Real.log y+x-y ≤ phi x := by
  rcases eq_or_lt_of_le hx with zero|pos
  · simp [← zero,phi,hy.le]
  have le := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log (div_nonneg pos.le hy.le)) hy.le
  rw [Real.log_div pos.ne' hy.ne',mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hy.ne'] at le
  unfold phi; linarith

theorem variational (P : Law α) (z R : α → ℝ) (hn : ∀ a, 0 ≤ z a) (hr : ∀ a, 0 < R a)
    (hZ : 0 < mean P z) (hR : 0 < mean P R) :
    mean P (fun a => z a*Real.log (R a)) - mean P z*Real.log (mean P R) ≤
      mean P (fun a => phi (z a))-phi (mean P z) := by
  let Z := mean P z
  let c := Z/mean P R
  have pc : 0 < c := div_pos hZ hR
  have h (a) : z a*Real.log (R a) + Real.log c*z a+z a-c*R a ≤ phi (z a) := by
    have t := tangent (hn a) (mul_pos pc (hr a)); rw [Real.log_mul pc.ne' (hr a).ne'] at t
    linarith
  have h' := mean_mono P h
  simp only [mean_sub,mean_add,mean_scale] at h'
  change _ ≤ _ - phi Z
  have cancel : c*mean P R = Z := div_mul_cancel₀ _ hR.ne'
  rw [cancel,show Real.log c=Real.log Z-Real.log (mean P R) from Real.log_div hZ.ne' hR.ne'] at h'
  change _ + _ * Z+ Z-Z ≤ _ at h'
  change _ ≤ mean P (fun a => phi (z a))-Z*Real.log Z
  dsimp only [Z] at *; linarith

theorem mass_split {b : ℕ} (P : Law (Predicate b)) (W : Response b) (j n : ℕ) :
    mean (productLaw P j) (success P W n) = success P W (j+n) unitPred := by
  rw [prior_mean]; unfold success; rw [iterate_add]

theorem prefix_lower {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (honest : M.system.honest ≤ 1)
    (small : ((M.context+1 : ℕ) : ℝ)^2*M.error ≤ M.lower*M.p) (error : M.error ≤ M.p)
    (j n : ℕ) (length : j+n=M.context+1) :
    let P := mixture M.system
    let Z := M.iid W
    Z*((j:ℝ)*Real.log (1/M.system.honest)-prefixCost M) ≤ potential P W j n-phi Z := by
  let p := M.system.honest
  let t := M.context+1
  let P := mixture M.system
  let B := productLaw P j
  let Z := M.iid W
  let z := success P W n
  let C := 1/p^j
  let L := Real.log (1/p)
  let R (a : Predicate b) := if W a then C else 1
  let K := 1+M.bound*(M.upper+1)
  have pc : 0 < C := one_div_pos.mpr (pow_pos M.honest_pos _)
  have lpos : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ M.honest_pos).mpr (by simpa using honest))
  have lc : Real.log C = j*L := by simp [C,L,one_div,Real.log_inv,Real.log_pow]
  have pn : 0 < Z := lt_of_lt_of_le (mul_pos (mul_pos M.lower_pos h.1) (pow_pos M.honest_pos _)) h.2.2.1
  have nz : mean B z = Z := by rw [mass_split P W,length,← iid_eq]
  have rr (a) : 0 < R a := by dsimp [R]; split <;> positivity
  have r1 (a) : 1 ≤ R a := by
    dsimp [R]; split
    · exact (le_div_iff₀ (pow_pos M.honest_pos _)).mpr (by simpa using (pow_le_one₀ M.honest_pos.le honest : p^j ≤ 1))
    · exact le_rfl
  have rpos : 0 < mean B R := by
    have g := mean_mono B r1; rw [mean_const] at g; linarith
  have scaled : M.error ≤ p^j := error.trans (pow_le_pow_of_le_one M.honest_pos.le honest (by omega : j ≤ M.context+1))
  have rmax : mean B R ≤ K := by
    have le (a) : R a ≤ 1+C*indicator (W a) := by cases e : W a <;> simp [R,e,indicator]
    have avg := mean_mono B le
    rw [mean_add,mean_const,mean_scale] at avg
    have ev : mean B (fun a => indicator (W a)) = success P W j unitPred := prior_mean P j _
    rw [ev] at avg
    have pat := Lax641446.PrefixShortening.pattern_bound M T v W h j (by omega)
    have h1 := mul_le_mul_of_nonneg_left scaled pc.le
    have unit : C*p^j=1 := one_div_mul_cancel (pow_ne_zero _ M.honest_pos.ne')
    have pbound : C*success P W j unitPred ≤ v*(M.upper+1) := by
      calc
        _ ≤ C*(v*(M.upper*p^j+M.error)) := mul_le_mul_of_nonneg_left pat pc.le
        _ = v*(M.upper*(C*p^j)+C*M.error) := by ring
        _ ≤ v*(M.upper+1) := by rw [unit,mul_one]; exact mul_le_mul_of_nonneg_left (add_le_add_right (h1.trans_eq unit) _) h.1.le
    dsimp only [K]
    linarith [mul_le_mul_of_nonneg_right h.2.1 (by linarith [M.upper_nonneg] : 0 ≤ M.upper+1)]
  have weighted : mean B (fun a => z a*Real.log (R a)) = (Z-lost P W j n)*Real.log C := by
    have e (a) : z a*Real.log (R a) = Real.log C*(z a-(if W a then 0 else z a)) := by
      cases ha : W a <;> simp [R,ha,mul_comm]
    simp only [e,mean_scale,mean_sub,nz]
    exact mul_comm ..
  have gone : lost P W j n * j ≤ Z := by
    have ls := Lax641446.PrefixShortening.lost_bound M T v W h j n length.le
    have jle : (j:ℝ) ≤ (t:ℝ) := by exact_mod_cast (by omega : j ≤ t)
    have nle : (n:ℝ) ≤ (t:ℝ) := by exact_mod_cast (by omega : n ≤ t)
    have area : (n:ℝ)*j ≤ (t:ℝ)^2 := (mul_le_mul nle jle (by positivity) (by positivity)).trans_eq (sq _).symm
    calc
      _ ≤ (n*(M.error*v))*j := mul_le_mul_of_nonneg_right ls (by positivity)
      _ = ((n:ℝ)*j)*(M.error*v) := by ring
      _ ≤ (t:ℝ)^2*(M.error*v) := mul_le_mul_of_nonneg_right area (mul_nonneg M.error_pos.le h.1.le)
      _ = ((t:ℝ)^2*M.error)*v := by ring
      _ ≤ (M.lower*M.p)*v := mul_le_mul_of_nonneg_right small h.1.le
      _ = M.lower*v*M.p := by ring
      _ ≤ _ := h.2.2.1
  have lower := variational B z R (success_nonnegative P W _) rr (nz.symm ▸ pn) rpos
  rw [nz,weighted,lc] at lower
  have logBound := mul_le_mul_of_nonneg_left (Real.log_le_log rpos rmax) pn.le
  change Z*((j:ℝ)*L-(L+Real.log K)) ≤ mean B (fun a => phi (z a))-phi Z
  linarith [mul_le_mul_of_nonneg_right gone lpos]

theorem step_exists (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (d : ℝ) (total : f 0+N*d ≤ f N) :
    ∃ i < N, d ≤ f (i+1)-f i := by
  by_contra! bad
  have le (i : ℕ) (hi : i ≤ N) : f i ≤ f 0+i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have before := ih (by omega)
      have last := bad i (by omega)
      rw [Nat.cast_succ,add_mul,one_mul]; linarith
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have before := le n (by omega)
  have last := bad n (by omega)
  rw [Nat.cast_succ,add_mul,one_mul] at total
  linarith

/--
---
conclusion: Lax641446.PrefixInformation.large_increment
---
Tilt the reference law by the honest reciprocal to the retained length on
successful shortened conjunctions. Pattern averaging bounds its normalizing
mass. Replacements by true bound the success-conditioned mass of the
complement. The chain-rule increments up to this length telescope, so one
of the earlier coordinates carries at least the resulting average entropy.
-/
theorem large_increment {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (honest : M.system.honest ≤ 1)
    (small : ((M.context+1 : ℕ) : ℝ)^2*M.error ≤ M.lower*M.p) (error : M.error ≤ M.p)
    (J : ℕ) (hJ : 0 < J) (length : J ≤ M.context+1) :
    ∃ j m, ∃ (_ : j < J) (_ : j+m = M.context) (pos : 0 < normalizer (mixture M.system) W j m),
      let P := mixture M.system
      Real.log (1/M.system.honest)-prefixCost M/J ≤
        mean (conditioned P W j m pos) (fun a => mean P (fun r => phi (density P W m a r))) := by
  let t := M.context+1
  let P := mixture M.system
  let Z := M.iid W
  let L := Real.log (1/M.system.honest)
  let V (i : ℕ) := potential P W i (t-i)
  have posJ : (0:ℝ) < J := by exact_mod_cast hJ
  have start : V 0 = phi Z := by
    dsimp only [V,potential,Nat.sub_zero]; rw [prior_mean]; change phi (success P W t unitPred) = phi Z
    rw [← iid_eq]
  have full := prefix_lower M T v W h honest small error J (t-J) (by omega)
  change Z*((J:ℝ)*L-prefixCost M) ≤ V J - phi Z at full
  let d := L-prefixCost M/J
  have eq : (J:ℝ)*(Z*d) = Z*((J:ℝ)*L-prefixCost M) := by
    dsimp [d]; field_simp
  have sum : V 0+(J:ℝ)*(Z*d) ≤ V J := by rw [start,eq]; linarith
  obtain ⟨j,hj,step⟩ := step_exists V J hJ (Z*d) sum
  let m := M.context-j
  have len : j+m=M.context := by dsimp [m]; omega
  have pos := normalization_positive M len h
  refine ⟨j,m,hj,len,pos,?_⟩
  change d ≤ mean (conditioned P W j m pos) (fun a => mean P (fun r => phi (density P W m a r)))
  rw [Lax641446.PrefixInformation.chain P W pos,show normalizer P W j m = Z from normalizer_eq M len W]
  have posZ : 0 < Z := pos.trans_eq (normalizer_eq M len W)
  refine (le_div_iff₀ posZ).mpr ?_
  dsimp only [V] at step
  rw [show t-(j+1)=m by dsimp [t,m]; omega,show t-j=m+1 by dsimp [t,m]; omega,mul_comm Z d] at step
  exact step

end
end Lax641446Proofs.PrefixInformation
