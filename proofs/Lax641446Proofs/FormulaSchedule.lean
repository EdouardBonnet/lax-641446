import Lax641446.FormulaSchedule
import Lax641446Proofs.ScoreTestParameters
import Lax641446Proofs.FundedHistory

namespace Lax641446Proofs.FormulaSchedule
open Lax641446.ScoreTestParameters Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.FormulaSchedule
noncomputable section

theorem signs (q : ℕ) : 0 < capture q ∧ 0 < firstSignal q ∧ 0 < clip q ∧ 0 < moment q ∧
    0 < gamma q ∧ 0 < intensity q ∧ 0 < lower q ∧ 0 < upper q := by
  have t : 0 ≤ T q := by unfold T; positivity
  have c : 0 < capture q := by unfold capture; positivity
  have c1 : 0 < firstSignal q := by unfold firstSignal; positivity
  have B : 0 < clip q := by unfold clip; positivity
  have K : 0 < moment q := by unfold moment; positivity
  have γ : 0 < gamma q := by unfold gamma; positivity
  have a : 0 < intensity q := by unfold intensity; positivity
  exact ⟨c,c1,B,K,γ,a,by unfold lower; positivity,by unfold upper; positivity⟩

/--
---
conclusion: Lax641446.FormulaSchedule.controls
---
The inverse refresh rate is an integer for the chosen target. Substituting
the capture constant in the rational formulas gives the clipping and
threshold inequalities before any conjunction length has been chosen.
-/
theorem controls (q : ℕ) (hq : 0 < q) :
    let ρ := 1/(2048*(T q)^2)
    0 < ρ ∧ ρ≤1 ∧ 1≤(degree q:ℝ)*ρ ∧ 0 < error q ∧ 160000*error q ≤ capture q ∧
      1≤clip q ∧ 3200*(T q+1) ≤ clip q*capture q ∧ 0 < gamma q ∧
      16*gamma q*moment q ≤ firstSignal q ∧ 8*lower q*(T q+1) ≤ intensity q := by
  obtain ⟨c,c1,B,K,γ,a,lo,up⟩ := signs q
  have t : (1:ℝ)≤T q := by
    have q1 : (1:ℝ)≤q := by exact_mod_cast hq
    unfold T; linarith
  have d : (degree q:ℝ)=2048*(T q)^2 := by simp [degree,T]
  have inv : (1:ℝ)≤2048*(T q)^2 := by nlinarith [sq_nonneg (T q-1)]
  dsimp only
  refine ⟨by positivity, (div_le_one (by positivity)).mpr inv,?_,by unfold error; positivity,?_,?_,?_,γ,?_,?_⟩
  · rw [d,mul_one_div_cancel (by positivity : 2048*T q^2≠0)]
  · unfold error; linarith
  · unfold clip; exact le_add_of_nonneg_right (by positivity)
  · unfold clip
    field_simp
    nlinarith
  · unfold gamma; field_simp; rfl
  · unfold lower; field_simp; rfl

theorem calibrate (q : ℕ) (hq : 0<q) (C : Common) : ∃ A : Calibration q, A.common=C := by
  obtain ⟨c,c1,B,K,γ,a,lo,up⟩ := signs q
  have t : 0 < T q := by unfold T; positivity
  let E := upper q*C.hit/C.error+1
  have p := C.hit_pos
  have ε := C.error_pos
  have L : (0:ℝ)<C.modes := by exact_mod_cast C.modes_pos
  have ep : 0 < E := by dsimp [E]; positivity
  let bound := min (intensity q*C.hit/2*gamma q/80) ((2*lower q*C.hit*(T q+1))*gamma q/(E*(80*C.modes)))
  have pos : 0 < bound := by dsimp [bound]; exact lt_min (by positivity) (by positivity)
  obtain ⟨δ,hδ,small⟩ := exists_rat_btwn pos
  have left := small.le.trans (min_le_left _ _ : bound ≤ _)
  have right := small.le.trans (min_le_right _ _ : bound ≤ _)
  have ws : 80*(δ:ℝ)/gamma q ≤ intensity q*C.hit/2 := by
    apply (div_le_iff₀ γ).mpr
    linarith [(le_div_iff₀ (by norm_num : (0:ℝ)<80)).mp left]
  have we : E*((80:ℝ)*C.modes*δ/gamma q)≤2*lower q*C.hit*(T q+1) := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ γ).mpr
    have le := (le_div_iff₀ (mul_pos ep (mul_pos (by norm_num) L))).mp right
    linarith only [le]
  obtain ⟨m,hm'⟩ := exists_nat_gt (32*clip q*moment q*(T q+3)/(firstSignal q*δ))
  have mp : 0 < m := by
    apply (Nat.cast_pos (α := ℝ)).mp
    exact (show (0:ℝ)<32*clip q*moment q*(T q+3)/(firstSignal q*δ) by positivity).trans hm'
  have room : 32*clip q*moment q*(T q+3)≤(m:ℝ)*firstSignal q*δ := by
    simpa [mul_assoc] using (div_le_iff₀ (mul_pos c1 hδ)).mp hm'.le
  let A : Calibration q := ⟨C,δ,m,by exact_mod_cast hδ,mp,ws,we,room⟩
  exact ⟨A,rfl⟩

/--
---
conclusion: Lax641446.FormulaSchedule.family
---
After the common formula presentation fixes the hit rates and menu size,
choose a positive rational below both allowed endpoint errors. The
Archimedean property supplies a single number of stages sufficient for
the clipping argument. Apply the funding theorem once at the common
program arity, before taking any formula as input.
-/
theorem family (q : ℕ) (hq : 0 < q) (mix : ℝ) (hm : 0 < mix) :
    ∃ A : Calibration q, Nonempty (Plan (A.funding hq) A.common.queries) ∧
      ∀ F, Nonempty (Presentation A.common mix (lower q) (upper q) (clip q) F) := by
  obtain ⟨c,c1,B,K,γ,a,lo,up⟩ := signs q
  obtain ⟨C,all⟩ := Lax641446Proofs.ScoreTestParameters.presentations mix (lower q) (upper q) (clip q) hm lo up.le
  obtain ⟨A,rfl⟩ := calibrate q hq C
  exact ⟨A,Lax641446Proofs.FundedHistory.exists_plan (A.funding hq) A.common.queries,all⟩

/--
---
conclusion: Lax641446.FormulaSchedule.width_bounds
---
The exact number of modes includes every vertical and both orientations
of every ordered law. Eighty times that count dominates the combined
coefficient in the threshold error. The numerical choices therefore
supply the bounds required by the exterior-selection theorem.
-/
theorem width_bounds {q : ℕ} (A : Calibration q) {mix : ℝ} {F : Lax641446.GapReduction.Formula}
    (E : Presentation A.common mix (lower q) (upper q) (clip q) F) :
    16/gamma q ≤ E.M.upper ∧ 8*E.M.lower*(T q+1) ≤ intensity q ∧
      80*A.delta/gamma q ≤ intensity q*E.M.p/2 ∧
      (E.M.upper*E.M.p/E.M.error+1)*((16*(Fintype.card (Lax641446.WidthThreshold.Vertical E.M):ℝ)+
        80*(Fintype.card (Lax641446.WidthThreshold.Ordered E.M):ℝ))*A.delta/gamma q) ≤ 2*E.M.lower*E.M.p*(T q+1) := by
  obtain ⟨c,c1,B,K,γ,a,lo,up⟩ := signs q
  have t : 0 ≤ T q := by unfold T; positivity
  have p := A.common.hit_pos
  have eps := A.common.error_pos
  have delta : (0:ℝ)≤A.delta := by exact_mod_cast A.delta_pos.le
  rw [E.upper_eq,E.lower_eq,E.hit_eq,E.error_eq]
  refine ⟨le_rfl,?_,A.width_signal,?_⟩
  · unfold lower
    field_simp
    rfl
  · apply le_trans _ A.width_error
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ γ.le
    apply mul_le_mul_of_nonneg_right _ delta
    rw [←E.modes_eq,Lax641446.ScorePathMenu.modes]
    push_cast
    linarith [Nat.cast_nonneg (Fintype.card (Lax641446.WidthThreshold.Vertical E.M)) (α := ℝ),
      Nat.cast_nonneg (Fintype.card (Lax641446.WidthThreshold.Ordered E.M)) (α := ℝ)]

end
end Lax641446Proofs.FormulaSchedule
