import Lax641446.ScoreReplacementCost
import Lax641446Proofs.ScorePathMenu
import Lax641446Proofs.ScoreResampling

namespace Lax641446Proofs.ScoreReplacementCost
open MeasureTheory ProbabilityTheory Filter
open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.ScorePathMenu
open Lax641446.PrimaryScoreLaw Lax641446.FiniteWeights Lax641446.ScoreReplacementCost
open Lax641446Proofs.ScorePathMenu hiding distribution match_probability oriented
open scoped Classical
noncomputable section
variable {b : ℕ}

private theorem path_m (M : Tests b) (m : Mode M) (σ : Bool) (w : Assignment b) : Measurable (fun x => path M m σ x w) := by
  have a : Measurable (fun x : Data b => indicator (x.1.1 w)) :=
    (measurable_of_finite indicator).comp ((measurable_pi_apply w).comp (measurable_fst.comp measurable_fst))
  have d : Measurable (fun x : Data b => indicator (x.1.2 w)) :=
    (measurable_of_finite indicator).comp ((measurable_pi_apply w).comp (measurable_snd.comp measurable_fst))
  rcases m with v | ⟨j,o⟩ | side
  · dsimp [path,endpoints]; fun_prop
  · cases o <;> dsimp [path,endpoints] <;> fun_prop
  · cases side <;> dsimp [path,endpoints] <;> fun_prop

private theorem path_cap (M : Tests b) (m : Mode M) (σ : Bool) (w : Assignment b) :
    ∀ᵐ x ∂dataLaw M m, |path M m σ x w| ≤ 1 := by
  filter_upwards [Lax641446.ScorePathMenu.oriented M m] with x hx using (hx σ w).2.2.2

private theorem trial_integral (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (f : Option (Tag M J) × Data b → ℝ) (mf : Measurable f) (hi : ∀ c, Integrable (fun x => f (c,x)) (payload M J c)) :
    (∫ z, f z ∂trial M J α h0 h1) =
      ∑ c, (labels M J α h0 h1).weight c * ∫ x, f (c,x) ∂payload M J c := by
  let P := labels M J α h0 h1
  have mk (c : Option (Tag M J)) : Measurable (fun x : Data b => (c,x)) := measurable_const.prodMk measurable_id
  have int (c) : Integrable f ((payload M J c).map (fun x => (c,x))) :=
    (integrable_map_measure mf.aestronglyMeasurable (mk c).aemeasurable).2 (hi c)
  rw [trial,integral_finsetSum_measure (fun c _ => (int c).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_smul_measure,integral_map (mk c).aemeasurable mf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (P.nonnegative c),smul_eq_mul]

private def chosen (M : Tests b) {J : ℕ} (c : Fin J) (w : Assignment b) (a : ℝ) (z : Option (Tag M J) × Data b) : ℝ :=
  match z.1 with
  | none => a
  | some t => sign t.2.2 * path M t.1 (t.2.1 c) z.2 w

private theorem chosen_m (M : Tests b) {J : ℕ} (c : Fin J) (w : Assignment b) (a : ℝ) : Measurable (chosen M c w a) := by
  apply measurable_from_prod_countable_right
  intro l
  cases l with
  | none => exact measurable_const
  | some t => exact measurable_const.mul (path_m M t.1 (t.2.1 c) w)

private theorem chosen_bound (M : Tests b) {J : ℕ} (c : Fin J) (w : Assignment b) (a : ℝ)
    (t : Tag M J) : ∀ᵐ x ∂payload M J (some t), |chosen M c w a (some t,x)| ≤ 1 := by
  filter_upwards [path_cap M t.1 (t.2.1 c) w] with x cap
  cases s : t.2.2 <;> simpa [chosen,sign,s] using cap

private theorem average_choice (M : Tests b) {J : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (c : Fin J) (w : Assignment b) (a : ℝ) : (∫ z, chosen M c w a z ∂trial M J α h0 h1) = (1-α)*a := by
  let f := chosen M c w a
  have mf := chosen_m M c w a
  have hi (t : Option (Tag M J)) : Integrable (fun x => f (t,x)) (payload M J t) := by
    cases t with
    | none => exact integrable_const _
    | some t => exact .of_bound ((mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1 (chosen_bound M c w a t)
  rw [trial_integral M J α h0 h1 f mf hi,Fintype.sum_option]
  have cancel : (∑ t : Tag M J, (labels M J α h0 h1).weight (some t)*∫ x, f (some t,x) ∂payload M J (some t)) = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro m _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro τ _
    simp [f,chosen,labels,payload,sign,integral_neg]
  rw [cancel,add_zero]
  simp [f,chosen,labels]

private theorem law_ae (M : Tests b) {J : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (c : Fin J) (w : Assignment b) :
    ∀ᵐ z ∂trial M J α h0 h1, ∀ a : ℝ, |a| ≤ 1 → |chosen M c w a z| ≤ 1 := by
  let P := labels M J α h0 h1
  let law (t : Option (Tag M J)) := ENNReal.ofReal (P.weight t) • (payload M J t).map (fun x => (t,x))
  have ok (t : Option (Tag M J)) : ∀ᵐ z ∂law t, |chosen M c w 0 z| ≤ 1 := by
    apply Measure.ae_smul_measure
    have mk : Measurable (fun x : Data b => (t,x)) := measurable_const.prodMk measurable_id
    apply (ae_map_iff mk.aemeasurable (measurableSet_le (continuous_abs.measurable.comp (chosen_m M c w 0)) measurable_const)).2
    cases t with
    | none => exact Eventually.of_forall fun _ => by simp [chosen]
    | some t => exact chosen_bound M c w 0 t
  have finite (S : Finset (Option (Tag M J))) : ∀ᵐ z ∂∑ t ∈ S, law t, |chosen M c w 0 z| ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert t S ht ih => rw [Finset.sum_insert ht,ae_add_measure_iff]; exact ⟨ok t,ih⟩
  filter_upwards [finite Finset.univ] with z bound
  obtain ⟨t,x⟩ := z
  cases t with
  | none => exact fun a cap => cap
  | some t => exact fun a _ => bound

theorem state_bound (M : Tests b) (P : Law (Predicate b)) {J : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∀ᵐ z ∂law M P J α h0 h1, ∀ w (cell : Assignment b → Fin J),
      |z.1.2*indicator (z.1.1 w)| ≤ 1 ∧
      |update M cell (fun x => z.1.2*indicator (z.1.1 x)) z.2 w| ≤ 1 := by
  let R := (pmf P).toMeasure.prod amplitude
  let Q := trial M J α h0 h1
  have hQ : IsProbabilityMeasure Q := (Lax641446.ScorePathMenu.distribution M J α h0 h1).1
  have ha : ∀ᵐ z ∂R, |z.2| ≤ 1 := (Measure.quasiMeasurePreserving_snd (μ := (pmf P).toMeasure) (ν := amplitude)).ae
    Lax641446Proofs.PrimaryScoreLaw.amplitude_support
  have all : ∀ᵐ z ∂Q, ∀ c : Fin J, ∀ w : Assignment b, ∀ a : ℝ, |a| ≤ 1 → |chosen M c w a z| ≤ 1 :=
    ae_all_iff.2 (fun c => ae_all_iff.2 (fun w => law_ae M α h0 h1 c w))
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := R) (ν := Q)).ae ha,
    (Measure.quasiMeasurePreserving_snd (μ := R) (ν := Q)).ae all] with z amp cap
  intro w cell
  have base : |z.1.2*indicator (z.1.1 w)| ≤ 1 := by cases z.1.1 w <;> simp [indicator,amp]
  refine ⟨base,?_⟩
  convert cap (cell w) w _ base using 1
  obtain ⟨a,t,x⟩ := z
  cases t <;> rfl

private theorem square_choice (M : Tests b) {J : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (c : Fin J) (w : Assignment b) (a : ℝ) (cap : |a| ≤ 1) :
    (∫ z, (chosen M c w a z-a)^2 ∂trial M J α h0 h1) ≤ 4*α := by
  let f := fun z => (chosen M c w a z-a)^2
  have mf : Measurable f := ((chosen_m M c w a).sub measurable_const).pow_const _
  have bound (t : Tag M J) : ∀ᵐ x ∂payload M J (some t), |f (some t,x)| ≤ 4 := by
    filter_upwards [chosen_bound M c w a t] with x hx
    have bd : |chosen M c w a (some t,x)-a| ≤ 2 := (abs_sub _ _).trans (by linarith)
    exact (abs_pow _ _).le.trans (by nlinarith only [pow_le_pow_left₀ (abs_nonneg _) bd 2])
  have hi (t : Option (Tag M J)) : Integrable (fun x => f (t,x)) (payload M J t) := by
    cases t with
    | none => exact integrable_const (μ := payload M J none) ((a-a)^2)
    | some t => exact .of_bound ((mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 4 (bound t)
  rw [trial_integral M J α h0 h1 f mf hi,Fintype.sum_option]
  have top (t : Tag M J) : (∫ x, f (some t,x) ∂payload M J (some t)) ≤ 4 :=
    (le_abs_self _).trans (by simpa using norm_integral_le_of_norm_le_const (μ := payload M J (some t)) (f := fun x => f (some t,x)) (C := 4) (bound t))
  have rest := Finset.sum_le_sum (s := (Finset.univ : Finset (Tag M J))) (fun t _ =>
    mul_le_mul_of_nonneg_left (top t) ((labels M J α h0 h1).nonnegative (some t)))
  simp only [f,chosen,sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero,mul_zero,zero_add]
  apply rest.trans
  have : Nonempty (Tag M J) := ⟨.inr (.inr false),fun _ => false,false⟩
  have ne : (Fintype.card (Tag M J):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ _ : Tag M J, (α/Fintype.card (Tag M J))*4) ≤ _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_of_eq
  field_simp

theorem difference_m (M : Tests b) {J : ℕ} (cell : Assignment b → Fin J) (w : Assignment b) :
    Measurable (difference M cell w) := by
  let old (z : Predicate b × ℝ) := z.2*indicator (z.1 w)
  have mo : Measurable old := measurable_snd.mul ((measurable_of_finite indicator).comp ((measurable_pi_apply w).comp measurable_fst))
  let flag (t : Option (Tag M J)) : ℝ := if t.isSome then 1 else 0
  have eq (z : State M J) : difference M cell w z =
      chosen M (cell w) w 0 z.2 - flag z.2.1*old z.1 := by
    obtain ⟨a,t,x⟩ := z
    cases t <;> simp [difference,Lax641446.ScorePathMenu.update,chosen,flag,old]
  simp only [funext eq]
  exact ((chosen_m M (cell w) w 0).comp measurable_snd).sub
    (((measurable_of_finite flag).comp (measurable_fst.comp measurable_snd)).mul (mo.comp measurable_fst))

/--
---
conclusion: Lax641446.ScoreReplacementCost.slot
---
At fixed primary value the two independent signs of a replacement
cancel in the mean. The original predicate times its symmetric
amplitude is centered. The squared displacement vanishes on shared
slots and is at most four on the replacement branch.
-/
theorem slot (M : Tests b) (P : Law (Predicate b)) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (cell : Assignment b → Fin J) (w : Assignment b) :
    let d := difference M cell w
    let μ := law M P J α h0 h1
    MemLp d 2 μ ∧ (∫ z, d z ∂μ) = 0 ∧ (∫ z, (d z)^2 ∂μ) ≤ 4*α := by
  let R := (pmf P).toMeasure.prod amplitude
  let Q := trial M J α h0 h1
  let d := difference M cell w
  let old (z : Predicate b × ℝ) := z.2*indicator (z.1 w)
  have qprob : IsProbabilityMeasure Q := (Lax641446.ScorePathMenu.distribution M J α h0 h1).1
  have bounded : ∀ᵐ z ∂R, |old z| ≤ 1 := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (pmf P).toMeasure) (ν := amplitude)).ae
      Lax641446Proofs.PrimaryScoreLaw.amplitude_support] with z hz
    cases eq : z.1 w <;> simp [old,eq,indicator,hz]
  have center : (∫ z, old z ∂R) = 0 := by
    have zero : (∫ a, a ∂amplitude) = 0 := by
      rw [Lax641446Proofs.PrimaryScoreLaw.amplitude_integral (fun a => a) (continuous_id.intervalIntegrable ..).1,integral_id]
      norm_num
    have eq (z : Predicate b × ℝ) : old z = indicator (z.1 w)*z.2 := mul_comm _ _
    simp only [eq,R,integral_prod_mul (fun r : Predicate b => indicator (r w)) (fun a : ℝ => a),zero,mul_zero]
  have shape (z : State M J) : d z = chosen M (cell w) w (old z.1) z.2 - old z.1 := by
    obtain ⟨a,t,x⟩ := z
    cases t <;> rfl
  have support := law_ae M α h0 h1 (cell w) w
  have upper : ∀ᵐ z ∂R.prod Q, |d z| ≤ 2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := R) (ν := Q)).ae bounded,
      (Measure.quasiMeasurePreserving_snd (μ := R) (ν := Q)).ae support] with z hp ht
    rw [shape]
    exact (abs_sub _ _).trans (by linarith only [ht _ hp,hp])
  have lp : MemLp d 2 (R.prod Q) := .of_bound (difference_m M cell w).aestronglyMeasurable 2 upper
  refine ⟨lp,?_,?_⟩
  · change (∫ z, d z ∂R.prod Q) = 0
    rw [integral_prod _ (lp.integrable one_le_two)]
    have average (x : Predicate b × ℝ) (hx : |old x| ≤ 1) :
        (∫ t, d (x,t) ∂Q) = -α*old x := by
      have hi : Integrable (chosen M (cell w) w (old x)) Q := .of_bound (chosen_m M _ _ _).aestronglyMeasurable 1
        (support.mono fun t ht => ht _ hx)
      simp only [shape,integral_sub hi (integrable_const (μ := Q) (old x)),integral_const,
        average_choice M α h0 h1 (cell w) w (old x),Q]
      simp
      ring
    calc
      _ = ∫ x, -α*old x ∂R := integral_congr_ae (bounded.mono fun x hx => average x hx)
      _ = 0 := by rw [integral_const_mul,center,mul_zero]
  · change (∫ z, (d z)^2 ∂R.prod Q) ≤ 4*α
    rw [integral_prod _ lp.integrable_sq]
    have le (x : Predicate b × ℝ) (hx : |old x| ≤ 1) : (∫ t, (d (x,t))^2 ∂Q) ≤ 4*α := by
      simpa only [shape] using square_choice M α h0 h1 (cell w) w (old x) hx
    exact (integral_mono_ae lp.integrable_sq.integral_prod_left (integrable_const (μ := R) (4*α))
      (bounded.mono le)).trans (by simp)

/--
---
conclusion: Lax641446.ScoreReplacementCost.stage
---
Independent centered replacements add their variances. The funded
scale bounds the second moment of their sum by $16\alpha/(pM)$.
Cauchy--Schwarz then gives the expected absolute displacement.
-/
theorem stage (M : Tests b) (P : Law (Predicate b)) (J n : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (cell : Assignment b → Fin J) (w : Assignment b) (s p : ℝ) (m : ℕ)
    (positive : 0 < p) (stages : 0 < m) (scale : n*s^2*p*m ≤ 4) :
    (∫ x, |displacement M cell w s x| ∂Measure.pi (fun _ : Fin n => law M P J α h0 h1)) ≤
      4*Real.sqrt (α/(p*m)) := by
  let μ := law M P J α h0 h1
  have prob : IsProbabilityMeasure μ := by
    have := (Lax641446.ScorePathMenu.distribution M J α h0 h1).1
    dsimp [μ,law]
    infer_instance
  let d := difference M cell w
  let Q := Measure.pi (fun _ : Fin n => μ)
  let D (x : Fin n → State M J) := ∑ i, d (x i)
  obtain ⟨lp,zero,sec⟩ := Lax641446.ScoreReplacementCost.slot M P J α h0 h1 cell w
  have part (i : Fin n) := lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have total : MemLp D 2 Q := memLp_finsetSum Finset.univ (fun i _ => part i)
  have mean0 : (∫ x, D x ∂Q) = 0 := by
    rw [show (∫ x, D x ∂Q) = ∑ i : Fin n, ∫ x, d (x i) ∂Q from
      integral_finsetSum Finset.univ (fun i _ => (part i).integrable one_le_two)]
    apply Finset.sum_eq_zero
    intro i _
    have q := measurePreserving_eval (fun _ : Fin n => μ) i
    have push : Q.map (Function.eval i) = μ := q.map_eq
    calc
      _ = ∫ y, d y ∂Q.map (Function.eval i) := (integral_map (μ := Q) (f := d) q.measurable.aemeasurable
        (difference_m M cell w).aestronglyMeasurable).symm
      _ = 0 := by rw [push]; exact zero
  have eq : variance D Q = ∑ i : Fin n, variance d μ := by
    change variance (fun x : Fin n → State M J => ∑ i, d (x i)) Q = _
    have funsum : D = ∑ i : Fin n, fun x => d (x i) := by funext x; simp [D,Finset.sum_apply]
    rw [show (fun x : Fin n → State M J => ∑ i, d (x i)) = D from rfl,funsum]
    exact variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => d) (fun _ => lp)
  rw [variance_eq_integral total.aemeasurable,mean0] at eq
  simp only [sub_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  have v := variance_eq_integral lp.aemeasurable
  rw [zero] at v
  simp only [sub_zero] at v
  have abs_sq : (∫ x, |D x| ∂Q)^2 ≤ (∫ x, (D x)^2 ∂Q) := by
    have v := variance_nonneg (fun x => |D x|) Q
    have abs_lp : MemLp (fun x => |D x|) 2 Q := total.norm
    rw [variance_eq_sub abs_lp] at v
    simpa only [Pi.pow_apply,sq_abs] using sub_nonneg.mp v
  have moment : (∫ x, |D x| ∂Q)^2 ≤ n*(4*α) := by
    rw [eq] at abs_sq
    exact abs_sq.trans (mul_le_mul_of_nonneg_left (v.le.trans sec) (Nat.cast_nonneg _))
  have denom : 0 < p*m := mul_pos positive (by exact_mod_cast stages)
  have scale' : s^2*(n:ℝ)*(p*m) ≤ 4 := by linarith only [scale]
  have abs_s := mul_le_mul_of_nonneg_left moment (sq_nonneg s)
  have up : (|s| * (∫ x, |D x| ∂Q))^2 ≤ 16*(α/(p*m)) := by
    rw [mul_pow,sq_abs]
    apply abs_s.trans
    rw [← mul_div_assoc,le_div_iff₀ denom]
    nlinarith only [mul_le_mul_of_nonneg_right scale' h0]
  have root := Real.sq_sqrt (div_nonneg h0 denom.le)
  change (∫ x, |s*D x| ∂Q) ≤ _
  simp_rw [abs_mul,integral_const_mul]
  nlinarith only [up,root,Real.sqrt_nonneg (α/(p*m))]

end
end Lax641446Proofs.ScoreReplacementCost
