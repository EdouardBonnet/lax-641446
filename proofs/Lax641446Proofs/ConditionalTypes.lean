import Lax641446.ConditionalTypes
import Lax641446Proofs.PrefixShortening

namespace Lax641446Proofs.ConditionalTypes

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FiniteWeights Lax641446.PrefixLaws
open Lax641446.ConditionalTypes
open Lax641446Proofs.PrefixLaws Lax641446Proofs.ConditionalComparisons Lax641446Proofs.PrefixShortening
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

def powerLaw (P : Law α) (n : ℕ) := sampled (fun _ : Fin n => P)

def tag (s x : α) : ℝ := if x=s then 1 else 0

def deviation {n : ℕ} (s : α) (pi : ℝ) (l : Fin n → α) := (∑ i, (tag s (l i)-pi))/n

theorem wt_le_one (P : Law α) (s : α) : P.weight s ≤ 1 :=
  (Finset.single_le_sum (s:=Finset.univ) (f:=P.weight) (fun i _ => P.nonnegative i)
    (Finset.mem_univ s)).trans_eq P.total

theorem mean_tag (P : Law α) (s : α) : mean P (tag s) = P.weight s := by simp [mean,tag,mul_ite]

theorem abs_mean (P : Law α) (f : α → ℝ) : |mean P f| ≤ mean P (fun r => |f r|) := by
  apply abs_le.mpr; constructor
  · have le := mean_mono P (fun a => neg_le_abs (f a)); simp only [mean,mul_neg,Finset.sum_neg_distrib] at le ⊢
    linarith
  · exact mean_mono P (fun a => le_abs_self (f a))

theorem mean_univ (P : Law α) (f : β → α → ℝ) : mean P (fun a => ∑ i, f i a) = ∑ i, mean P (f i) := by
  unfold mean; simp only [Finset.mul_sum]; exact Finset.sum_comm

omit [Fintype α] in
theorem deviation_le {n : ℕ} (s : α) {pi : ℝ} (hp : 0 ≤ pi) (hp1 : pi ≤ 1) (l : Fin n → α) :
    |deviation s pi l| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simp [deviation]
  have pn : (0:ℝ) < n := by exact_mod_cast pos
  rw [deviation,abs_div,abs_of_pos pn]; apply (div_le_iff₀ pn).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      dsimp only [tag]; split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = 1*n := by simp

theorem mean_abs_sq (P : Law α) (f : α → ℝ) :
    (mean P (fun a => |f a|))^2 ≤ mean P (fun a => (f a)^2) := by
  let m := mean P (fun a => |f a|)
  have point (a : α) : 0 ≤ (f a)^2-(2*m)*|f a|+m^2 := by nlinarith [sq_nonneg (|f a|-m),sq_abs (f a)]
  have avg := mean_nonneg P point
  rw [mean_add,mean_sub,mean_scale,mean_const] at avg
  change 0 ≤ _ -(2*m)*m+m^2 at avg
  change m^2 ≤ _; linarith

theorem deviation_mean (P : Law α) (s : α) (n : ℕ) :
    mean (powerLaw P n) (fun l => |deviation s (P.weight s) l|) ≤ Real.sqrt n/(2*n) := by
  let u (x : α) := tag s x - P.weight s
  let c (k : ℕ) (l : Fin k → α) := ∑ i, u (l i)
  have pu : mean P u = 0 := by dsimp [u]; rw [mean_sub,mean_tag,mean_const,sub_self]
  have variance : mean P (fun x => (u x)^2) ≤ 1/4 := by
    have point (x) : (u x)^2 = (1-2*P.weight s)*tag s x+(P.weight s)^2 := by
      dsimp only [u,tag]; split <;> ring
    simp_rw [point]; rw [mean_add,mean_scale,mean_tag,mean_const]
    nlinarith [sq_nonneg (P.weight s-1/2)]
  have cons {k : ℕ} (a : α) (l : Fin k → α) : c (k+1) (Fin.cons a l) = u a+c k l := by
    unfold c; rw [Fin.sum_univ_succ]; rfl
  have moments (k : ℕ) : mean (powerLaw P k) (c k) = 0 ∧ mean (powerLaw P k) (fun l => (c k l)^2) ≤ k/4 := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      have lin (a : α) : mean (powerLaw P k) (fun l => c (k+1) (Fin.cons a l)) = u a := by
        simp only [cons,mean_add,mean_const,ih.1,add_zero]
      have square (a : α) : mean (powerLaw P k) (fun l => (c (k+1) (Fin.cons a l))^2) ≤ (u a)^2+k/4 := by
        have p (l : Fin k → α) : (c (k+1) (Fin.cons a l))^2 = (u a)^2+2*u a*c k l+(c k l)^2 := by rw [cons]; ring
        simp only [p,mean_add,mean_const,mean_scale,ih.1,mul_zero,add_zero]
        exact add_le_add le_rfl ih.2
      constructor
      · rw [powerLaw,mean_cons]
        change mean P (fun a => mean (powerLaw P k) _) = 0
        simpa only [lin] using pu
      · rw [powerLaw,mean_cons]
        change mean P (fun a => mean (powerLaw P k) _) ≤ _
        refine (mean_mono P square).trans ?_
        rw [mean_add,mean_const,Nat.cast_succ]; linarith
  have sq := (mean_abs_sq (powerLaw P n) (c n)).trans (moments n).2
  have h : mean (powerLaw P n) (fun l => |c n l|) ≤ Real.sqrt n/2 := by
    apply le_of_sq_le_sq <;> nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n), Real.sqrt_nonneg (n:ℝ)]
  change mean (powerLaw P n) (fun l => |c n l/(n:ℝ)|) ≤ _
  simp only [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),mean_div]
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring)

def kernel {b n : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (l : Fin n → Fin S.types) :=
  mean (sampled (fun i => S.law (l i))) (fun r => indicator (W (meet a (conjunction r))))

def weighted {b n : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (g : (Fin n → Fin S.types) → ℝ) :=
  mean (powerLaw S.mix n) (fun l => kernel S W a l*g l)

theorem kpos {b n : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (l : Fin n → Fin S.types) :
    0 ≤ kernel S W a l := mean_nonneg _ fun r => by cases W _ <;> norm_num [indicator]

theorem kw_one {b n : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) :
    weighted (n:=n) S W a (fun _ => 1) = success (mixture S) W n a := by
  have e := sampled_mixture (fun _ : Fin n => S.mix) S.law (fun r => indicator (W (meet a (conjunction r))))
  have full := Lax641446.PrefixLaws.law_iterate (mixture S) n (fun a => indicator (W a)) a
  rw [productLaw,mean_map] at full
  simp only [weighted,mul_one]
  exact e.symm.trans full

theorem k_cons {b n : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (s : Fin S.types)
    (l : Fin n → Fin S.types) : kernel S W a (Fin.cons s l) = mean (S.law s) (fun r => kernel S W (meet a r) l) := by
  unfold kernel; rw [mean_cons]; simp only [Fin.cons_zero,Fin.cons_succ,conjunction_cons,← meet_assoc]

theorem kw_first {b m : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (s : Fin S.types) :
    weighted (n:=m+1) S W a (fun l => tag s (l 0)) =
      S.mix.weight s * mean (S.law s) (fun r => success (mixture S) W m (meet a r)) := by
  rw [weighted,powerLaw,mean_cons]
  simp only [Fin.cons_zero,k_cons]
  have swap (t : Fin S.types) : mean (powerLaw S.mix m) (fun l => mean (S.law t) (fun r => kernel S W (meet a r) l) * tag s t) =
      (mean (S.law t) (fun r => success (mixture S) W m (meet a r))) * tag s t := by
    rw [show (fun l : Fin m → Fin S.types => mean (S.law t) (fun r => kernel S W (meet a r) l) * tag s t) =
      (fun l => tag s t*mean (S.law t) (fun r => kernel S W (meet a r) l)) from funext fun l => mul_comm ..]
    rw [mean_scale,mean_swap]
    have eq (r) := kw_one (n:=m) S W (meet a r)
    simp only [weighted,mul_one] at eq
    simp_rw [eq]; ring
  change mean S.mix (fun t => mean (powerLaw S.mix m) _) = _
  simp_rw [swap]
  simp [mean,tag,mul_ite]

theorem reindex {n : ℕ} (L : Fin n → Law α) (e : Equiv.Perm (Fin n)) (g : (Fin n → α) → ℝ) :
    mean (sampled L) (fun r => g (fun i => r (e i))) = mean (sampled (fun i => L (e i))) g := by
  let E : (Fin n → α) ≃ (Fin n → α) :=
    ⟨fun r i => r (e i),fun r i => r (e.symm i),fun _ => by simp,fun _ => by simp⟩
  have h := E.sum_comp (fun r => (∏ i, (L (e i)).weight (r i))*g r)
  change _ = ∑ r, (∏ i, (L (e i)).weight (r i))*g r
  rw [← h]; apply Finset.sum_congr rfl; intro r _
  change (∏ i, (L i).weight (r i))*g _ = (∏ i, (L (e i)).weight (r (e i)))*g _
  rw [Equiv.prod_comp e (fun i => (L i).weight (r i))]; rfl

theorem conj_perm {b n : ℕ} (e : Equiv.Perm (Fin n)) (v : Fin n → Predicate b) :
    conjunction (fun i => v (e i)) = conjunction v := by
  funext x; unfold conjunction; congr 1
  exact propext ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩

theorem kernel_perm {b n : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (l : Fin n → Fin S.types)
    (e : Equiv.Perm (Fin n)) : kernel S W a (fun i => l (e i)) = kernel S W a l := by
  unfold kernel
  rw [← reindex (fun i => S.law (l i)) e]; simp only [conj_perm]

theorem coord_eq {b m : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (s : Fin S.types) (i : Fin (m+1)) :
    weighted (n:=m+1) S W a (fun l => tag s (l i)) = weighted (n:=m+1) S W a (fun l => tag s (l 0)) := by
  let e := Equiv.swap (0:Fin (m+1)) i
  have h := reindex (fun _ : Fin (m+1) => S.mix) e
    (fun l => kernel S W a l*tag s (l 0))
  simp only [kernel_perm,show e 0=i from Equiv.swap_apply_left ..] at h
  exact h

theorem center_identity {b m : ℕ} (S : Primitive b) (W : Response b) (a : Predicate b) (s : Fin S.types) (pi : ℝ) :
    weighted (n:=m+1) S W a (deviation s pi) =
      S.mix.weight s * mean (S.law s) (fun r => success (mixture S) W m (meet a r))-pi*success (mixture S) W (m+1) a := by
  let Z := success (mixture S) W (m+1) a
  let C := S.mix.weight s * mean (S.law s) (fun r => success (mixture S) W m (meet a r))
  let A := powerLaw S.mix (m+1)
  let K := fun l : Fin (m+1) → Fin S.types => kernel S W a l
  have avg (i : Fin (m+1)) : mean A (fun l => K l*(tag s (l i)-pi)) = C-pi*Z := by
    simp_rw [mul_sub,show ∀ l, K l*pi = pi*K l from fun l => mul_comm ..]
    rw [mean_sub,mean_scale]
    have total := kw_one (n:=m+1) S W a
    simp only [weighted,mul_one] at total
    rw [show mean A K = Z from total]
    exact congrArg (fun x => x-pi*Z) ((coord_eq S W a s i).trans (kw_first S W a s))
  change mean A (fun l => K l*((∑ i, (tag s (l i)-pi))/(m+1 : ℕ))) = C-pi*Z
  simp only [← mul_div_assoc,Finset.mul_sum,mean_div,mean_univ,avg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

def mixedPrefix {b n : ℕ} (S : Primitive b) (l : Fin n → Fin S.types) :
    (j : ℕ) → Fin (n+j) → Law (Fin S.types)
  | 0 => fun i => certain (l i)
  | j+1 => Fin.cons S.mix (mixedPrefix S l j)

theorem mixed_kernel {b n : ℕ} (S : Primitive b) (W : Response b) (l : Fin n → Fin S.types) (j : ℕ) (a : Predicate b) :
    mean (sampled (fun i => blend (mixedPrefix S l j i) S.law)) (fun r => indicator (W (meet a (conjunction r)))) =
      iterate (mixture S) j (fun x => kernel S W x l) a := by
  induction j generalizing a with
  | zero => simp only [mixedPrefix,blend_certain,iterate,kernel]; rfl
  | succ j ih =>
    rw [mean_cons]; simp only [mixedPrefix,Fin.cons_zero,Fin.cons_succ,conjunction_cons,← meet_assoc]
    change mean (mixture S) _ = mean (mixture S) _
    exact mean_congr _ (fun r _ => ih (meet a r))

theorem mixed_target {b n : ℕ} (S : Primitive b) (l : Fin n → Fin S.types) (j : ℕ) :
    (∏ i, mean (mixedPrefix S l j i) S.target) = S.honest^j*(∏ i, S.target (l i)) := by
  induction j with
  | zero => simp [mixedPrefix,mean_certain]
  | succ j ih =>
    change (∏ i : Fin ((n+j)+1), mean ((Fin.cons S.mix (mixedPrefix S l j) : Fin ((n+j)+1) → Law (Fin S.types)) i) S.target) = _
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,ih,pow_succ]
    change S.honest*(S.honest^j*_)=_; ring

theorem kernel_bound {b j n : ℕ} (M : Tests b) {v : ℝ} {W : Response b} (h : M.accepts v W)
    (len : j+n=M.context+1) (l : Fin n → Fin M.system.types) :
    mean (productLaw (mixture M.system) j) (fun a => kernel M.system W a l) ≤
      v*(M.upper*(M.system.honest^j*(∏ i, M.system.target (l i)))+M.error) := by
  have gen {k : ℕ} (en : k=M.context+1) (I : Fin k → Law (Fin M.system.types)) :
      mean (sampled (fun i => blend (I i) M.system.law)) (fun r => indicator (W (conjunction r)))
        ≤ v*(M.upper*(∏ i, mean (I i) M.system.target)+M.error) := by subst k; exact averaged_pattern M h I
  have le := gen (by omega : n+j=M.context+1) (mixedPrefix M.system l j)
  have eq := mixed_kernel M.system W l j unitPred
  simp only [unit_meet,← prior_mean] at eq
  rwa [eq,mixed_target] at le

def tilted {b : ℕ} (S : Primitive b) (pos : 0 < S.honest) : Law (Fin S.types) where
  weight s := S.mix.weight s*S.target s/S.honest
  nonnegative s := div_nonneg (mul_nonneg (S.mix.nonnegative s) (S.range s).1) pos.le
  total := by rw [← Finset.sum_div]; exact div_self pos.ne'

theorem tilt_weight {b n : ℕ} (S : Primitive b) (pos : 0 < S.honest) (l : Fin n → Fin S.types) :
    (powerLaw (tilted S pos) n).weight l*S.honest^n = (powerLaw S.mix n).weight l*(∏ i, S.target (l i)) := by
  simp only [powerLaw,sampled,tilted,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact div_mul_cancel₀ _ (pow_ne_zero _ pos.ne')

theorem domination {b j n : ℕ} (M : Tests b) {v : ℝ} {W : Response b} (h : M.accepts v W)
    (len : j+n=M.context+1) (g : (Fin n → Fin M.system.types) → ℝ) (hg : ∀ l, 0 ≤ g l) :
    mean (productLaw (mixture M.system) j) (fun a => weighted M.system W a g) ≤
      v*(M.upper*M.p*mean (powerLaw (tilted M.system M.honest_pos) n) g + M.error*mean (powerLaw M.system.mix n) g) := by
  let S := M.system
  let B := productLaw (mixture S) j
  let O := powerLaw S.mix n
  let tiltedLaw := powerLaw (tilted S M.honest_pos) n
  let k (l : Fin n → Fin S.types) := mean B (fun a => kernel S W a l)
  have swap : mean B (fun a => weighted S W a g) = mean O (fun l => k l*g l) := by
    unfold weighted; rw [mean_swap]; apply mean_congr; intro l _
    rw [show (fun a => kernel S W a l*g l) = (fun a => g l*kernel S W a l) from funext fun a => mul_comm ..,mean_scale,mul_comm]
  rw [swap]
  have power : S.honest^j*S.honest^n=M.p := by rw [← pow_add,len]; rfl
  have term (l : Fin n → Fin S.types) : O.weight l*(k l*g l) ≤
      v*(M.upper*M.p*(tiltedLaw.weight l*g l)+M.error*(O.weight l*g l)) := by
    have le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (kernel_bound M h len l) (hg l)) (O.nonnegative l)
    have eq := tilt_weight S M.honest_pos l
    calc
      _ ≤ O.weight l*(v*(M.upper*(S.honest^j*(∏ i, S.target (l i)))+M.error)*g l) := le
      _ = v*(M.upper*(S.honest^j)*(O.weight l*(∏ i, S.target (l i)))*g l+M.error*(O.weight l*g l)) := by ring
      _ = _ := by rw [← eq,← power]; ring
  have le := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => term l)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at le
  exact le

/--
---
conclusion: Lax641446.ConditionalTypes.conditional_rate
---
Under the conditioned suffix law, exchangeability makes the next type mass
equal to the expected empirical frequency. Take absolute values and average
over the prefix. Full pattern domination transfers the deviation to an
independent type sequence with the honest tilted law and to a residual
sequence of total mass controlled by the test error.
-/
theorem conditional_rate {b j m : ℕ} (M : Tests b) (v : ℝ) (W : Response b) (h : M.accepts v W)
    (len : j+m=M.context) (pos : 0 < normalizer (mixture M.system) W j m) (s : Fin M.system.types) :
    let P := mixture M.system
    mean (conditioned P W j m pos)
      (fun a => |M.system.mix.weight s * mean (M.system.law s) (density P W m a) -
        M.system.mix.weight s * (1/M.system.honest) * M.system.target s|) ≤ typeRate M (m+1) := by
  let S := M.system
  let P := mixture S
  let B := productLaw P j
  let Z := normalizer P W j m
  let z := success P W (m+1)
  let I := tilted S M.honest_pos
  let pi := I.weight s
  let g (l : Fin (m+1) → Fin S.types) := |deviation s pi l|
  let f (a : Predicate b) := S.mix.weight s*mean (S.law s) (density P W m a)-pi
  let V := Real.sqrt (m+1 : ℕ)/(2*(m+1 : ℕ))
  have pEq : S.mix.weight s*(1/S.honest)*S.target s=pi := by dsimp [pi,I,tilted]; ring
  change mean (conditioned P W j m pos) (fun a => |S.mix.weight s*mean (S.law s) (density P W m a)-
    S.mix.weight s*(1/S.honest)*S.target s|) ≤ _
  rw [pEq]
  have cancel : mean (conditioned P W j m pos) (fun a => |f a|) = mean B (fun a => z a*|f a|)/Z :=
    mean_posterior B z (success_nonnegative P W _) pos _
  change mean (conditioned P W j m pos) (fun a => |f a|) ≤ _
  rw [cancel]
  have point (a) : z a*|f a| ≤ weighted S W a g := by
    rcases eq_or_lt_of_le (success_nonnegative P W (m+1) a) with eq|hz
    · have eq' : z a=0 := eq.symm
      rw [eq',zero_mul]; exact mean_nonneg _ fun l => mul_nonneg (kpos ..) (abs_nonneg _)
    have eq' : z a*f a = weighted (n:=m+1) S W a (deviation s pi) := by
      rw [center_identity]
      change z a*(S.mix.weight s*mean (S.law s) (fun r => success P W m (meet a r)/z a)-pi) =
        S.mix.weight s*mean (S.law s) (fun r => success P W m (meet a r))-pi*z a
      rw [mean_div]
      field_simp [show z a≠0 from hz.ne']
    rw [← abs_of_pos (show 0 < z a from hz),← abs_mul,eq']
    refine (abs_mean _ _).trans_eq ?_
    apply mean_congr; intro l _; rw [abs_mul,abs_of_nonneg (kpos ..)]
  have avg := mean_mono B point
  have dom := domination M h (by omega : j+(m+1)=M.context+1) g (fun _ => abs_nonneg _)
  have pdev : mean (powerLaw I (m+1)) g ≤ V := deviation_mean I s _
  have odev : mean (powerLaw S.mix (m+1)) g ≤ 1 := by
    have le := mean_mono (powerLaw S.mix (m+1)) (deviation_le s (I.nonnegative s) (wt_le_one I s))
    exact le.trans_eq (mean_const _ _)
  have pp : 0 < M.p := pow_pos M.honest_pos _
  have raw : mean B (fun a => z a*|f a|) ≤ v*(M.upper*M.p*V+M.error) := by
    refine (avg.trans dom).trans (mul_le_mul_of_nonneg_left ?_ h.1.le)
    exact add_le_add (mul_le_mul_of_nonneg_left pdev (mul_nonneg M.upper_nonneg pp.le))
      ((mul_le_mul_of_nonneg_left odev M.error_pos.le).trans_eq (mul_one _))
  have sig : (M.lower*M.p)*v ≤ Z := by
    rw [show Z=M.iid W from normalizer_eq M len W]; nlinarith [h.2.2.1]
  have nonneg : 0 ≤ typeRate M (m+1) := by
    unfold typeRate; positivity [M.upper_nonneg,M.lower_pos,M.error_pos]
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ v*(M.upper*M.p*V+M.error) := raw
    _ = typeRate M (m+1)*((M.lower*M.p)*v) := by
      dsimp only [typeRate,V]; field_simp [M.lower_pos.ne',pp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left sig nonneg

end
end Lax641446Proofs.ConditionalTypes
