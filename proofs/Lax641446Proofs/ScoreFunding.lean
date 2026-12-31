import Lax641446.ScoreFunding
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreFunding
open Lax641446.ScoreFunding Lax641446.DemandSlots
noncomputable section

private theorem scales (u : ℝ) (hu : 0 < u) (N m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (s : ℚ), N ≤ n ∧ Even n ∧ 0 < s ∧ (s:ℝ) ≤ 1 ∧
      1 ≤ u*(s:ℝ)^2*n ∧ u*(s:ℝ)^2*n ≤ 4 ∧ m*(s:ℝ) ≤ c := by
  let bound := max (N:ℝ) (max (4/u) ((2*(m:ℝ)/c)^2/u))
  obtain ⟨l,hl⟩ := exists_nat_gt bound
  let n := 2*l
  have hn : bound ≤ (n:ℝ) := hl.le.trans (by dsimp [n]; push_cast; linarith)
  have nN : N ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have h4 : 4 ≤ u*(n:ℝ) := by
    have h := (div_le_iff₀ hu).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hn) : 4/u ≤ (n:ℝ))
    linarith
  have hm : (2*(m:ℝ)/c)^2 ≤ u*n := by
    have h := (div_le_iff₀ hu).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hn) : (2*(m:ℝ)/c)^2/u ≤ (n:ℝ))
    linarith
  let x := Real.sqrt (u*n)
  have x2 : x^2 = u*n := Real.sq_sqrt (by linarith)
  have xp : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have two : 2 ≤ x := by nlinarith
  have mx : 2*(m:ℝ)/c ≤ x := by nlinarith [sq_nonneg (x+2*(m:ℝ)/c), Real.sqrt_nonneg (u*n)]
  obtain ⟨s,ls,us⟩ := exists_rat_btwn (by exact div_lt_div_of_pos_right (by norm_num : (1:ℝ)<2) xp : 1/x<2/x)
  have sp : (0:ℝ)<s := (one_div_pos.mpr xp).trans ls
  have lower := (div_lt_iff₀ xp).mp ls
  have upper := (lt_div_iff₀ xp).mp us
  have prod : 0 ≤ (s:ℝ)*x := mul_nonneg sp.le xp.le
  refine ⟨n,s,nN,⟨l,by dsimp [n]; omega⟩,by exact_mod_cast sp,
    us.le.trans ((div_le_one xp).mpr two),?_,?_,?_⟩
  · calc
      1 ≤ ((s:ℝ)*x)^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) lower.le]
      _ = _ := by rw [mul_pow,x2]; ring
  · calc
      _ = ((s:ℝ)*x)^2 := by rw [mul_pow,x2]; ring
      _ ≤ 4 := by nlinarith [mul_self_le_mul_self prod upper.le]
  · have hm' := (div_le_iff₀ hc).mp mx
    nlinarith only [mul_le_mul_of_nonneg_right hm' sp.le, mul_le_mul_of_nonneg_right upper.le hc.le]

private theorem budget_pos (P : Parameters) : 0 < P.budget := by
  unfold Parameters.budget
  have := P.stages_pos
  positivity

private theorem cap_pos (P : Parameters) : 0 < P.cap := by
  unfold Parameters.cap
  have := P.stages_pos
  have := P.T_pos
  have := P.e_pos
  have := budget_pos P
  positivity

/--
---
conclusion: Lax641446.ScoreFunding.Parameters.choose
---
Choose the replacement rate below the squared displacement allowance.
A large batch pays the first marking term. A larger even stage pays
the second and makes deletion of the batch cheap. Finally choose the
smoothing radius below the 4 positive bounds now determined.
-/
theorem choose (P : Parameters) (J : ℕ) (Λ : ℝ) (positive : 0 < Λ) : ∃ S, P.Funded J Λ S := by
  have T := P.T_pos
  have M : 0 < (P.stages:ℝ) := by exact_mod_cast P.stages_pos
  have L : 0 < (P.modes:ℝ) := by exact_mod_cast P.modes_pos
  have p := P.p_pos
  have q := P.least_pos
  have e := P.e_pos
  have d := P.delta_pos
  have η := budget_pos P
  have C := cap_pos P
  let c := P.budget/(2*P.T*P.stages*Λ)
  have cp : 0<c := by dsimp [c]; positivity
  let v := min P.cap c
  have vp : 0<v := lt_min C cp
  obtain ⟨α,αp,hα⟩ := exists_pos_rat_lt (lt_min (lt_min (by norm_num : (0:ℝ)<1/2) e)
    (show 0<P.p*P.stages*(v/4)^2 by positivity))
  have rel : (α:ℝ) ≤ P.p*P.stages*(v/4)^2 := hα.le.trans (min_le_right _ _)
  have disp : 4*Real.sqrt ((α:ℝ)/(P.p*P.stages)) ≤ v := by
    have hrat : (α:ℝ)/(P.p*P.stages) ≤ (v/4)^2 := (div_le_iff₀ (mul_pos p M)).mpr (by linarith)
    have hroot := Real.sqrt_le_sqrt hrat
    rw [Real.sqrt_sq (by positivity)] at hroot
    linarith
  let G := P.families J
  have Gp : 0<G := by dsimp [G,Parameters.families]; positivity
  let β := (α:ℝ)/G
  have βp : 0<β := div_pos (by exact_mod_cast αp) Gp
  let a := min P.p (P.Δ*β)
  have ap : 0<a := lt_min p (mul_pos d βp)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*P.T*G/(P.budget*a*β*P.least))
  obtain ⟨N,hN⟩ := exists_nat_gt (4*P.T/(P.budget*a*P.p))
  obtain ⟨n,s,size,even,sp,s1,slo,shi,batch⟩ :=
    scales (P.p*P.stages) (mul_pos p M) (max (max (2*m) (4*P.degree)) N) m c cp
  have mp : 0<(m:ℝ) := (show 0<2*P.T*G/(P.budget*a*β*P.least) by positivity).trans hm
  have enough : N ≤ n := (le_max_right _ _).trans size
  have nbound := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast enough)
  have np : 0<(n:ℝ) := (show 0<4*P.T/(P.budget*a*P.p) by positivity).trans nbound
  have sr : 0<(s:ℝ) := by exact_mod_cast sp
  let sh := P.e*P.p*(s:ℝ)^2
  let en := (s:ℝ)*P.Δ/(2:ℝ)^J
  have shpos : 0<sh := by dsimp [sh]; positivity
  have enpos : 0<en := by dsimp [en]; positivity
  obtain ⟨ξ,ξp,hξ⟩ := exists_pos_rat_lt (lt_min (lt_min C cp)
    (lt_min (show 0<P.budget*sh/P.T by positivity) (show 0<P.budget*en/P.T by positivity)))
  have ξsmall := hξ.le.trans (min_le_left _ _)
  have ξpaid := hξ.le.trans (min_le_right _ _)
  have pay (y : ℝ) (h : y ≤ c+c) : P.T*P.stages*Λ*y ≤ P.budget := by
    calc
      _ ≤ P.T*P.stages*Λ*(c+c) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp [c]; field_simp; ring
  refine ⟨⟨α,m,n,s,ξ⟩, ⟨by exact_mod_cast mp, (le_max_left _ _).trans ((le_max_left _ _).trans size), even,
    (le_max_right _ _).trans ((le_max_left _ _).trans size), αp, hα.le.trans ((min_le_left _ _).trans (min_le_left _ _)),
    hα.le.trans ((min_le_left _ _).trans (min_le_right _ _)), sp,s1,by linarith only [slo],by linarith only [shi],ξp,
    disp.trans (min_le_left _ _), ξsmall.trans (min_le_left _ _), ?_,?_,?_,?_,?_⟩⟩
  · change P.T/a*(G/(m*β*P.least)+2/(n*P.p)) ≤ P.budget
    have h1 := (div_lt_iff₀ (by positivity : 0<P.budget*a*β*P.least)).mp hm
    have h2 := (div_lt_iff₀ (by positivity : 0<P.budget*a*P.p)).mp nbound
    have t1 : P.T/a*(G/(m*β*P.least)) ≤ P.budget/2 := by
      field_simp [ap.ne',mp.ne',βp.ne',q.ne']
      nlinarith only [h1]
    have t2 : P.T/a*(2/(n*P.p)) ≤ P.budget/2 := by
      field_simp [ap.ne',np.ne',p.ne']
      nlinarith only [h2]
    rw [mul_add]
    linarith
  · change P.T*P.stages*Λ*(4*Real.sqrt _ + (ξ:ℝ)) ≤ P.budget
    have h := add_le_add (disp.trans (min_le_right _ _)) (ξsmall.trans (min_le_right _ _))
    exact pay _ h
  · exact pay _ (add_le_add batch (ξsmall.trans (min_le_right _ _)))
  · change P.T/sh*(ξ:ℝ) ≤ P.budget
    have h := (le_div_iff₀ T).mp (ξpaid.trans (min_le_left _ _))
    rw [div_mul_eq_mul_div,div_le_iff₀ shpos]
    linarith
  · change P.T/en*(ξ:ℝ) ≤ P.budget
    have h := (le_div_iff₀ T).mp (ξpaid.trans (min_le_right _ _))
    rw [div_mul_eq_mul_div,div_le_iff₀ enpos]
    linarith

/--
---
conclusion: Lax641446.ScoreFunding.Parameters.schedule
---
Induction fixes the preceding smoothing radius and formal cell count
before choosing another stage. The variance inequalities from each
stage give the admissible demand scales after the last choice.
-/
theorem schedule (P : Parameters) (cells : List StageChoice → ℕ) (positive : ∀ ss, 0 < cells ss) :
    ∃ (initial : ℚ) (ss : List StageChoice), 0 < initial ∧ (initial:ℝ) ≤ P.cap ∧
      ss.length = P.stages ∧ P.Schedule cells initial ss ∧ Admissible P.p (ss.map StageChoice.stage) := by
  obtain ⟨ξ,hξ,ξcap⟩ := exists_pos_rat_lt (cap_pos P)
  have build (k : ℕ) : ∃ ss : List StageChoice, ss.length = k ∧ P.Schedule cells ξ ss ∧
      0 < (ss.head?.map StageChoice.noise).getD ξ ∧ ∀ S ∈ ss, |(S.scale:ℝ)| ≤ 1 ∧
        1 ≤ P.p*(S.scale:ℝ)^2*P.stages*S.slots ∧ P.p*(S.scale:ℝ)^2*P.stages*S.slots ≤ 4 := by
    induction k with
    | zero => exact ⟨[],rfl,.nil,hξ,by simp⟩
    | succ k ih =>
      obtain ⟨ss,len,prior,noise,bounds⟩ := ih
      have J := positive ss
      have ζ : (0:ℝ) < ((ss.head?.map StageChoice.noise).getD ξ:ℚ) := by exact_mod_cast noise
      obtain ⟨S,ok⟩ := Lax641446.ScoreFunding.Parameters.choose P (cells ss) (15*(cells ss:ℝ)/(8*((ss.head?.map StageChoice.noise).getD ξ:ℚ)))
        (by positivity)
      refine ⟨S::ss,by simp [len],.cons prior ok,ok.noise_pos,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · have hs : (0:ℝ) < i.scale := by exact_mod_cast ok.scale_pos
        exact ⟨(abs_of_pos hs).trans_le ok.scale_one,ok.scale_lower,ok.scale_upper⟩
      · exact bounds i hi
  obtain ⟨ss,len,plan,_,bounds⟩ := build P.stages
  refine ⟨ξ,ss,hξ,ξcap.le,len,plan,P.p_pos.le,P.p_one,by simpa [len] using P.stages_pos,?_⟩
  intro j hj
  obtain ⟨S,mem,rfl⟩ := List.mem_map.mp hj
  simpa only [List.length_map,len,StageChoice.stage] using bounds S mem

/--
---
conclusion: Lax641446.ScoreFunding.Parameters.total
---
The replacement and smoothing caps together pay half the per-form
budget for a cumulative demand comparison. Across all stages the
combined allocation for the tunable comparisons is less than 1.
-/
theorem total (P : Parameters) :
    (P.T*P.stages/P.e)*(2*P.stages*P.cap) = P.budget/2 ∧
    (P.stages:ℝ)*(5+2*(P.modes:ℝ))*P.budget < 1 := by
  have h := P.T_pos
  have he := P.e_pos
  have hm : 0 < (P.stages:ℝ) := by exact_mod_cast P.stages_pos
  have hl : 0 ≤ (P.modes:ℝ) := by positivity
  constructor
  · unfold Parameters.cap
    field_simp
    ring
  · unfold Parameters.budget
    rw [mul_one_div,div_lt_one (by positivity)]
    nlinarith only [hm, mul_nonneg hm.le hl]

end
end Lax641446Proofs.ScoreFunding
