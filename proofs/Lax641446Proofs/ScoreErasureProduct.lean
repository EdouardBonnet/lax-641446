import Lax641446.ScoreErasureProduct
import Lax641446Proofs.ScoreErasure

namespace Lax641446Proofs.ScoreErasureProduct
open MeasureTheory ProbabilityTheory Filter
open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.PrimaryScoreLaw Lax641446.TruthSlots
open Lax641446.FiniteWeights Lax641446.EntropyRounding Lax641446.ScoreErasureProduct
open Lax641446Proofs.PrefixLaws Lax641446Proofs.PrimaryScoreLaw
noncomputable section

def Regular {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

theorem Regular.integrable {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ} (h : Regular f)
    (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨mf,C,hC⟩ := h
  exact .of_bound mf.aestronglyMeasurable C (Eventually.of_forall hC)

theorem Regular.sub {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ} (h : Regular f) (j : Regular g) :
    Regular (fun x => f x-g x) := by
  obtain ⟨mf,C,hC⟩ := h
  obtain ⟨mg,D,hD⟩ := j
  exact ⟨mf.sub mg,C+D,fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Regular.sq {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ} (h : Regular f) :
    Regular (fun x => (f x)^2) := by
  obtain ⟨mf,C,hC⟩ := h
  exact ⟨mf.pow_const 2,C^2,fun x => (abs_pow _ _).le.trans (pow_le_pow_left₀ (abs_nonneg _) (hC x) _)⟩

theorem Regular.scale {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ} (h : Regular f) (q : ℝ) :
    Regular (fun x => q*f x) := by
  obtain ⟨mf,C,hC⟩ := h
  exact ⟨measurable_const.mul mf,|q| *C,fun x => (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg q))⟩

theorem Regular.comp {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {f : Ω → ℝ} (h : Regular f) {g : A → Ω} (mg : Measurable g) : Regular (fun a => f (g a)) := by
  obtain ⟨mf,C,hC⟩ := h
  exact ⟨mf.comp mg,C,fun a => hC _⟩

private theorem regular_mean {Ω α : Type} [MeasurableSpace Ω] [Fintype α] (Q : Law α)
    (h : α → Ω → ℝ) (ok : ∀ i, Regular (h i)) : Regular (fun x => mean Q (fun i => h i x)) := by
  choose C cap using fun i => (ok i).2
  constructor
  · exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (ok i).1
  · refine ⟨∑ i, |Q.weight i| *C i,fun x => (Finset.abs_sum_le_sum_abs ..).trans ?_⟩
    exact Finset.sum_le_sum fun i _ => (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (cap i x) (abs_nonneg _))

private theorem integral_mean {Ω α : Type} [MeasurableSpace Ω] [Fintype α] (Q : Law α)
    (μ : Measure Ω) [IsFiniteMeasure μ] (h : α → Ω → ℝ) (ok : ∀ i, Regular (h i)) :
    mean Q (fun i => ∫ x, h i x ∂μ) = ∫ x, mean Q (fun i => h i x) ∂μ := by
  unfold mean
  rw [integral_finsetSum Finset.univ (f := fun i x => Q.weight i*h i x) (fun i _ => ((ok i).integrable μ).const_mul _)]
  simp only [integral_const_mul]

private theorem shift_m {b} (s : ℝ) (r : Predicate b) :
    Measurable (fun z : Score b × ℝ => shift z.1 s r z.2) := by
  apply measurable_pi_lambda
  intro w
  exact ((measurable_pi_apply w).comp measurable_fst).add ((measurable_const.mul measurable_snd).mul measurable_const)

private theorem shift_at {b} (B : Score b) (s : ℝ) (r : Predicate b) : Measurable (shift B s r) :=
  (shift_m s r).comp (measurable_const.prodMk measurable_id)

private theorem keep {b} (B : Score b) (s : ℝ) (r : Predicate b) : shift B s r 0 = B := by
  funext w
  simp [shift]

private theorem regular_conditioned {b} (ss : List ℝ) (r : Fin ss.length → Predicate b)
    (F : Score b → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ B, |F B| ≤ C) :
    Measurable (conditioned ss r F) ∧ ∀ B, |conditioned ss r F B| ≤ C := by
  induction ss with
  | nil => exact ⟨mf,cap⟩
  | cons s ss ih =>
    obtain ⟨m,c⟩ := ih (fun i => r i.succ)
    have joint := m.comp (shift_m s (r 0))
    refine ⟨joint.stronglyMeasurable.integral_prod_right'.measurable,fun B => ?_⟩
    exact (norm_integral_le_of_norm_le_const (μ := amplitude)
      (f := fun a => conditioned ss (fun i => r i.succ) F (shift B s (r 0) a))
      (C := C) (Eventually.of_forall fun _ => c _)).trans (by simp)

private theorem regular_mixed {b} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ) (h : Regular F) :
    Regular (mixed P ss F) := by
  obtain ⟨mf,C,cap⟩ := h
  apply regular_mean
  intro i
  obtain ⟨m,c⟩ := regular_conditioned ss i F mf C cap
  exact ⟨m,C,c⟩

private theorem mixed_cons {b} (P : Law (Predicate b)) (s : ℝ) (ss : List ℝ) (F : Score b → ℝ)
    (h : Regular F) (B : Score b) : mixed P (s::ss) F B =
    mean P (fun r => ∫ a, mixed P ss F (shift B s r a) ∂amplitude) := by
  obtain ⟨mf,C,cap⟩ := h
  unfold mixed prior
  rw [mean_cons]
  apply congrArg (mean P)
  funext r
  simp only [conditioned, Fin.cons_zero, Fin.cons_succ]
  apply integral_mean
  intro r'
  have h := regular_conditioned ss r' F mf C cap
  exact Regular.comp (show Regular (conditioned ss r' F) from ⟨h.1,C,h.2⟩) (shift_at B s r)

/--
---
conclusion: Lax641446.ScoreErasureProduct.law
---
Fubini interchanges the finite predicate sum and the amplitude average.
The erasure atom leaves the preceding background fixed, so averaging all
presentations gives the same recursion as the primary demand law.
-/
theorem law {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ)
    (mf : Measurable F) (C : ℝ) (bounded : ∀ B, |F B| ≤ C) (B : Score b) :
    mixed P ss F B = ∫ Y, F (B+Y) ∂demand P ss := by
  rw [Lax641446.PrimaryScoreLaw.integrate P ss F mf C bounded]
  induction ss generalizing B with
  | nil => exact mean_const _ _
  | cons s ss ih =>
    have good := regular_mixed P ss F ⟨mf,C,bounded⟩
    obtain ⟨D,bd⟩ := good.2
    rw [mixed_cons P s ss F ⟨mf,C,bounded⟩ B]
    have each (r : Predicate b) : (∫ a, mixed P ss F (shift B s r a) ∂amplitude) =
        (1/2)*stack P ss F B+(1/4)*(∫ a in (-1:ℝ)..1, stack P ss F (shift B s r a)) := by
      rw [amplitude_average (fun a => mixed P ss F (shift B s r a)) (good.1.comp (shift_at B s r)) D (fun _ => bd _),keep]
      simp only [ih]
    simp only [each,mean_add,mean_const,mean_scale]
    rfl

private theorem spread_center {α : Type} [Fintype α] (Q : Law α) (f : α → ℝ) :
    spread Q f = mean Q (fun i => (f i-mean Q f)^2) := by
  let m := mean Q f
  have eq (i) : (f i-m)^2 = (f i)^2-(2*m)*f i+m^2 := by ring
  change spread Q f = mean Q (fun i => (f i-m)^2)
  simp only [eq,mean_add,mean_sub,mean_scale,mean_const,spread]
  dsimp [m]
  ring

private theorem spread_integral {Ω α : Type} [MeasurableSpace Ω] [Fintype α] (Q : Law α)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : α → Ω → ℝ) (ok : ∀ i, Regular (H i)) :
    spread Q (fun i => ∫ a, H i a ∂μ) ≤ ∫ a, spread Q (fun i => H i a) ∂μ := by
  let j (a : Ω) := mean Q (fun i => H i a)
  have good : Regular j := regular_mean Q H ok
  let D (i : α) (a : Ω) := H i a - j a
  have d (i) : Regular (D i) := (ok i).sub good
  have point (i) : (∫ a, D i a ∂μ)^2 ≤ ∫ a, (D i a)^2 ∂μ := by
    obtain ⟨md,C,bd⟩ := d i
    have lp : MemLp (D i) 2 μ := .of_bound md.aestronglyMeasurable C (Eventually.of_forall bd)
    have h := variance_nonneg (D i) μ
    rw [variance_eq_sub lp] at h
    exact sub_nonneg.mp h
  rw [spread_center,integral_mean Q μ H ok]
  calc
    _ = mean Q (fun i => (∫ a, D i a ∂μ)^2) := by
      apply congrArg (mean Q)
      funext i
      rw [show (∫ a, D i a ∂μ) = (∫ a, H i a ∂μ) - ∫ a, j a ∂μ from
        integral_sub ((ok i).integrable μ) (good.integrable μ)]
    _ ≤ mean Q (fun i => ∫ a, (D i a)^2 ∂μ) := mean_mono Q point
    _ = ∫ a, mean Q (fun i => (D i a)^2) ∂μ := integral_mean Q μ _ fun i => (d i).sq
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with a
      exact (spread_center Q (fun i => H i a)).symm

private theorem spread_cons {b n : ℕ} (P : Law (Predicate b)) (G : (Fin (n+1) → Predicate b) → ℝ) :
    spread (prior P (n+1)) G =
      mean P (fun r => spread (prior P n) (fun t => G (Fin.cons r t))) +
      spread P (fun r => mean (prior P n) (fun t => G (Fin.cons r t))) := by
  simp only [spread,prior,mean_cons,mean_sub]
  ring

private theorem contract_mixed {b} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ)
    (hF : Regular F) (B : Score b) :
    2*spread (prior P ss.length) (fun r => conditioned ss r F B) ≤
      mixed P ss (fun y => (F y)^2) B - (mixed P ss F B)^2 := by
  induction ss generalizing B with
  | nil => simp only [List.length_nil,conditioned,mixed,spread,mean_const]; ring_nf; exact le_rfl
  | cons s ss ih =>
    let Q := prior P ss.length
    let H (r : Predicate b) (t : Fin ss.length → Predicate b) (a : ℝ) := conditioned ss t F (shift B s r a)
    let Z (r : Predicate b) (t : Fin ss.length → Predicate b) := ∫ a, H r t a ∂amplitude
    let U := mixed P ss F
    let J (r : Predicate b) (a : ℝ) := U (shift B s r a)
    let V (r : Predicate b) (a : ℝ) := mixed P ss (fun y => (F y)^2) (shift B s r a)
    have rgH r t : Regular (H r t) := by
      obtain ⟨C,cap⟩ := hF.2
      have ht := regular_conditioned ss t F hF.1 C cap
      exact Regular.comp (show Regular _ from ⟨ht.1,C,ht.2⟩) (shift_at B s r)
    have ru : Regular U := regular_mixed P ss F hF
    have rj r : Regular (J r) := ru.comp (shift_at B s r)
    have rv r : Regular (V r) := (regular_mixed P ss _ hF.sq).comp (shift_at B s r)
    have rs r : Regular (fun a => spread Q (fun t => H r t a)) :=
      (regular_mean Q _ (fun t => (rgH r t).sq)).sub (rj r).sq
    have av r : mean Q (Z r) = ∫ a, J r a ∂amplitude := integral_mean Q amplitude (H r) (rgH r)
    have c r : 2*spread Q (Z r) ≤ (∫ a, V r a ∂amplitude) - ∫ a, (J r a)^2 ∂amplitude := by
      rw [← integral_sub ((rv r).integrable amplitude) ((rj r).sq.integrable amplitude)]
      calc
        _ ≤ 2 * ∫ a, spread Q (fun t => H r t a) ∂amplitude :=
          mul_le_mul_of_nonneg_left (spread_integral Q amplitude (H r) (rgH r)) (by norm_num)
        _ = _ := (integral_const_mul 2 _).symm
        _ ≤ _ := integral_mono (((rs r).scale 2).integrable amplitude)
          (((rv r).sub (rj r).sq).integrable amplitude) (fun a => ih (shift B s r a))
    have within := mean_mono P c
    rw [mean_scale,mean_sub] at within
    obtain ⟨C,cap⟩ := ru.2
    have between := Lax641446.ScoreErasure.contraction P J (fun r => (rj r).1) C (U B)
      (fun r a => cap _) (fun r => congrArg U (keep B s r))
    change 2*spread P (fun r => ∫ a, J r a ∂amplitude) ≤ (mean P (fun r => ∫ a, (J r a)^2 ∂amplitude)) -
      (mean P (fun r => ∫ a, J r a ∂amplitude))^2 at between
    have split : spread (prior P (s::ss).length) (fun r => conditioned (s::ss) r F B) =
        mean P (fun r => spread Q (Z r)) + spread P (fun r => ∫ a, J r a ∂amplitude) := by
      rw [← funext av]
      simpa only [Z,H,Q,conditioned,Fin.cons_succ,Fin.cons_zero,List.length_cons] using
        spread_cons P (fun r => conditioned (s::ss) r F B)
    rw [split,mixed_cons P s ss _ hF.sq,mixed_cons P s ss _ hF]
    change 2*(_+_) ≤ (mean P (fun r => ∫ a, V r a ∂amplitude)) - (mean P (fun r => ∫ a, J r a ∂amplitude))^2
    linarith only [within,between]

/--
---
conclusion: Lax641446.ScoreErasureProduct.contraction
---
Split the variance across the first presentation and the remaining
presentations. Averaging the first amplitude can only lower the
within-group variance. Induction bounds that term and the one-slot
erasure estimate bounds the between-group term. The two second moments
of the conditional mean cancel.
-/
theorem contraction {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (F : Score b → ℝ)
    (mf : Measurable F) (C : ℝ) (bounded : ∀ B, |F B| ≤ C) (B : Score b) :
    2*spread (prior P ss.length) (fun r => conditioned ss r F B) ≤
      (∫ Y, (F (B+Y))^2 ∂demand P ss) - (∫ Y, F (B+Y) ∂demand P ss)^2 := by
  have h : Regular F := ⟨mf,C,bounded⟩
  obtain ⟨m₂,c₂,b₂⟩ := h.sq
  rw [← Lax641446.ScoreErasureProduct.law P ss (fun x => (F x)^2) m₂ c₂ b₂, ← Lax641446.ScoreErasureProduct.law P ss F mf C bounded]
  exact contract_mixed P ss F h B

/--
---
conclusion: Lax641446.ScoreErasureProduct.binary
---
A binary lookup equals its own square. The variance left after revealing
all primary predicates is therefore at least half of its demand variance.
-/
theorem binary {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (h : Score b → Bool) (mh : Measurable h) :
    let F := fun y => indicator (h y)
    let m := ∫ y, F y ∂demand P ss
    let ν := m*(1-m)
    ν/2 ≤ ν-spread (prior P ss.length) (fun r => conditioned ss r F 0) := by
  let F (y : Score b) := indicator (h y)
  have mf : Measurable F := (measurable_of_finite indicator).comp mh
  have bd y : |F y| ≤ 1 := by cases hh : h y <;> norm_num [F,indicator,hh]
  have sq y : (F y)^2 = F y := by cases hh : h y <;> norm_num [F,indicator,hh]
  have H := Lax641446.ScoreErasureProduct.contraction P ss F mf 1 bd 0
  simp only [zero_add,sq] at H
  change ((∫ y, F y ∂demand P ss)*(1-∫ y, F y ∂demand P ss))/2 ≤
    (∫ y, F y ∂demand P ss)*(1-∫ y, F y ∂demand P ss)-spread (prior P ss.length) (fun r => conditioned ss r F 0)
  linarith only [H]

end
end Lax641446Proofs.ScoreErasureProduct
