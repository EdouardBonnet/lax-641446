import Lax641446.DemandSlots
import Mathlib.Tactic

namespace Lax641446Proofs.DemandSlots

open Lax641446.DemandSlots Lax641446.RoundedScores
noncomputable section

private theorem linear_integral (a : ℝ) : (∫ u in (-1:ℝ)..1, a*u) = 0 := by
  rw [intervalIntegral.integral_const_mul a (fun u : ℝ => u), integral_id]
  ring

private theorem quadratic_integral (x s V : ℝ) :
    (∫ u in (-1:ℝ)..1, (x+s*u)^2+V) = 2*(x^2+V)+(2/3)*s^2 := by
  calc
    _ = ∫ u in (-1:ℝ)..1, (x^2+V) + (2*x*s)*u + s^2*u^2 := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    _ = _ := by
      simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only [intervalIntegral.integral_add,
        linear_integral,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,integral_pow,smul_eq_mul]
      ring

private theorem quartic_integral (x s V F : ℝ) :
    (∫ u in (-1:ℝ)..1, (x+s*u)^4+6*(x+s*u)^2*V+F) =
      2*(x^4+6*x^2*V+F)+(2/3)*(6*x^2*s^2+6*s^2*V)+(2/5)*s^4 := by
  calc
    _ = ∫ u in (-1:ℝ)..1, (x^4+6*x^2*V+F) + (4*x^3*s+12*x*s*V)*u +
        (6*x^2*s^2+6*s^2*V)*u^2 + (4*x*s^3)*u^3 + s^4*u^4 := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    _ = _ := by
      simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only [intervalIntegral.integral_add,
        linear_integral,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,integral_pow,smul_eq_mul]
      ring

private def fourth (p : ℝ) : List ℝ → ℝ
  | [] => 0
  | s::ss => fourth p ss + 6*(p*s^2/6)*variance p ss + p*s^4/10

private theorem second_formula (p : ℝ) (ss : List ℝ) (x : ℝ) :
    average p ss (fun t => t^2) x = x^2+variance p ss := by
  induction ss generalizing x with
  | nil => simp [average,variance]
  | cons s ss ih =>
    simp only [average,step,ih,quadratic_integral,variance,List.map_cons,List.sum_cons]
    ring

private theorem fourth_formula (p : ℝ) (ss : List ℝ) (x : ℝ) :
    average p ss (fun t => t^4) x = x^4+6*x^2*variance p ss+fourth p ss := by
  induction ss generalizing x with
  | nil => simp [average,variance,fourth]
  | cons s ss ih =>
    simp only [average,step,ih,quartic_integral,fourth,variance,List.map_cons,List.sum_cons]
    ring

private theorem fourth_bound {p : ℝ} (hp : 0 ≤ p) (ss : List ℝ)
    (hs : ∀ s ∈ ss, |s| ≤ 1) : fourth p ss ≤ variance p ss + 3*(variance p ss)^2 := by
  induction ss with
  | nil => simp [variance,fourth]
  | cons s ss ih =>
    have H := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    have h := abs_le.mp (hs s (List.mem_cons_self ..))
    have h2 : s^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-s) (by linarith : 0 ≤ 1+s)]
    have h4 : s^4 ≤ s^2 := by nlinarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ 1-s^2)]
    change fourth p ss + 6*(p*s^2/6)*variance p ss + p*s^4/10 ≤
      p*s^2/6 + variance p ss + 3*(p*s^2/6 + variance p ss)^2
    nlinarith only [H, mul_le_mul_of_nonneg_left h4 hp, mul_nonneg hp (sq_nonneg s), sq_nonneg (p*s^2/6)]

private theorem symmetric (p : ℝ) (ss : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    average p ss (fun t => f (-t)) x = average p ss f (-x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [average,step,ih]
    have h := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=(1:ℝ))
      (f:=fun u => average p ss f (-x+s*u))
    simp only [neg_neg] at h
    congr 2
    refine Eq.trans ?_ h
    apply intervalIntegral.integral_congr
    intro u _
    apply congrArg (average p ss f)
    ring

private theorem stage_cons (p : ℝ) (j : Stage) (ss : List Stage) :
    variance p (scales (j::ss)) = j.size*(p*j.scale^2/6) + variance p (scales ss) := by
  simp [variance,scales,nsmul_eq_mul]

theorem stage_sum (p m : ℝ) (ss : List Stage)
    (h : ∀ j∈ss, 1 ≤ p*j.scale^2*m*j.size ∧ p*j.scale^2*m*j.size ≤ 4) :
    (ss.length:ℝ)/6 ≤ m*variance p (scales ss) ∧
      m*variance p (scales ss) ≤ 4*ss.length/6 := by
  induction ss with
  | nil => simp [scales,variance]
  | cons j ss ih =>
    have ⟨lower,upper⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have ⟨a,b⟩ := h j (List.mem_cons_self ..)
    rw [stage_cons]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> nlinarith only [lower,upper,a,b]

private theorem pow_bounded (k : ℕ) : BoundedOnIntervals (fun x => x^k) := by
  intro R _; refine ⟨R^k,fun x hx => ?_⟩
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx k

theorem template_moments {k : ℕ} (D : Lax641446.NumericalExperiments.Template k)
    (z : Fin D.seeds → (Fin D.dimension → ℝ) → ℝ) (p : ℝ) (stages : List Stage) (admits : Admissible p stages)
    (law : ∀ g : ℝ → ℝ, Measurable g → BoundedOnIntervals g → D.average (fun s x => g (z s x))=average p (scales stages) g 0) :
    (1:ℝ)/6 ≤ D.average (fun s x => (z s x)^2) ∧ D.average (fun s x => (z s x)^4) ≤ 4 ∧
    ∀ E : Set ℝ, MeasurableSet E → D.average (fun s x => E.indicator (fun _ => 1) (z s x)) =
      D.average (fun s x => E.indicator (fun _ => 1) (-z s x)) := by
  obtain ⟨hp,_,length,adm⟩ := admits
  let V := variance p (scales stages)
  have pos : (0:ℝ) < stages.length := by exact_mod_cast length
  have bounds := stage_sum p (stages.length:ℝ) stages (fun j hj => (adm j hj).2)
  have lower : 1/6 ≤ V := (mul_le_mul_iff_right₀ pos).mp (by dsimp [V]; linarith [bounds.1])
  have upper : V ≤ 2/3 := (mul_le_mul_iff_right₀ pos).mp (by dsimp [V]; linarith [bounds.2])
  have small (s : ℝ) (hs : s ∈ scales stages) : |s| ≤ 1 := by
    obtain ⟨j,hj,hit⟩ := List.mem_flatMap.mp hs
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hit
    exact (adm j hj).1
  refine ⟨?_,?_,?_⟩
  · rw [law _ (by fun_prop) (pow_bounded 2),second_formula]
    simpa using lower
  · rw [law _ (by fun_prop) (pow_bounded 4),fourth_formula]
    simp only [zero_pow (by decide : (4:ℕ) ≠ 0),zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,zero_mul,zero_add]
    have bound := fourth_bound hp _ small
    change fourth p (scales stages) ≤ V+3*V^2 at bound
    apply le_trans (b := (2:ℝ)) _ (by norm_num)
    nlinarith only [bound,upper,mul_nonneg (by linarith : 0 ≤ 2/3-V) (by linarith : 0 ≤ 2/3+V)]
  · intro E hE
    let f (t : ℝ) := E.indicator (fun _ => (1:ℝ)) t
    have hm : Measurable f := measurable_const.indicator hE
    have one (x : ℝ) : |f x| ≤ 1 := by by_cases h : x ∈ E <;> simp [f,Set.indicator,h]
    have hb : BoundedOnIntervals f := fun _ _ => ⟨1,fun x _ => one x⟩
    have hr : BoundedOnIntervals (fun x => f (-x)) := fun _ _ => ⟨1,fun x _ => one (-x)⟩
    change D.average (fun s x => f (z s x)) =
      D.average (fun s x => f (-(z s x)))
    rw [law _ hm hb,law (fun x => f (-x)) (hm.comp measurable_neg) hr,symmetric,neg_zero]


/--
---
conclusion: Lax641446.DemandSlots.moments
---
Integrate one uniform amplitude at a time. Each slot of scale $s$ adds $ps^2/6$
to the second moment. The fourth moment of the sum is at most its variance plus
3 times the square of its variance. Reflection of each integration variable
gives the symmetry of the entire law.
-/
theorem moments (X : Source) (yes : AtWitness X) : Lax641446.ScoreMoments.Moments X := by
  obtain ⟨w,p,js,adm,law,cost⟩ := yes
  have h := template_moments X.demand (fun s x => X.demandScore s x w) p js adm law
  exact ⟨w,h.1,h.2.1,h.2.2,cost⟩

end
end Lax641446Proofs.DemandSlots
