import Lax641446.ReweightedInstances
import Lax641446.RepresentativeGap

namespace Lax641446Proofs.ReweightedInstances

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters Lax641446.CompiledInstances
open Lax641446.ReweightedInstances

private theorem demand_change (K : Core) (S : Finset (Fin K.graph.n)) :
    demand S ≤ demand (rounded K S) + K.graph.n * (moved K S : ℚ) := by
  let U := rounded K S
  have hS := Finset.card_sdiff_add_card_inter S U
  have hU := Finset.card_sdiff_add_card_inter U S
  rw [Finset.inter_comm U S] at hU
  have ha : S.card ≤ K.graph.n := by simpa using S.card_le_univ
  have hb : U.card ≤ K.graph.n := by simpa using U.card_le_univ
  have h₁ : S.card ≤ U.card + moved K S := by unfold moved; change S.card ≤ U.card + ((S \ U).card + (U \ S).card); omega
  have h₂ : U.card ≤ S.card + moved K S := by unfold moved; change U.card ≤ S.card + ((S \ U).card + (U \ S).card); omega
  have ha' : (S.card : ℚ) ≤ K.graph.n := by exact_mod_cast ha
  have hb' : (U.card : ℚ) ≤ K.graph.n := by exact_mod_cast hb
  have diff : |(S.card : ℚ) - U.card| ≤ moved K S := by
    rw [abs_le]; constructor
    · have h : (U.card : ℚ) ≤ S.card + moved K S := by exact_mod_cast h₂
      linarith
    · have h : (S.card : ℚ) ≤ U.card + moved K S := by exact_mod_cast h₁
      linarith
  have factor : |(K.graph.n : ℚ) - S.card - U.card| ≤ K.graph.n := by rw [abs_le]; constructor <;> linarith
  have estimate := (le_abs_self (((S.card : ℚ) - U.card) * (K.graph.n - S.card - U.card))).trans
    ((abs_mul _ _).le.trans (mul_le_mul diff factor (abs_nonneg _) (by positivity)))
  change demand S ≤ demand U + _
  unfold demand
  rw [Nat.cast_sub ha, Nat.cast_sub hb]
  linarith only [estimate]

private theorem pay_for_moves {h n x y e t : ℚ} (hh : 0 ≤ h) (hn : 0 < n)
    (changeBound : x ≤ y+n*e) (core : 22*h*y/n^2 ≤ t) :
    h*x/n^2 ≤ t/22+(h/n)*e := by
  calc
    _ ≤ h*(y+n*e)/n^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left changeBound hh) (by positivity)
    _ = (22*h*y/n^2)/22+(h/n)*e := by field_simp
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right core (by norm_num)) le_rfl

/--
---
conclusion: Lax641446.ReweightedInstances.reduction
---
Use the representative gap with $q=22h$. Divide its intercluster capacities by 22 and give every star edge weight $h/n$. Moving one vertex changes the number of separated pairs by at most $n$. The stars therefore pay for every change of side and add at most $h$ total capacity.
-/
theorem reduction (h : ℕ) (hh : 0 < h) :
  ∃ (W : ℚ) (J : Formula → Graph), Polytime encodeFormula encodeGraph J ∧
    ∀ F, totalWeight (J F) ≤ W ∧ (Satisfiable F → Yes (J F)) ∧ (¬ Satisfiable F → No h (J F)) := by
  obtain ⟨W,K,writer,weight,yes,no⟩ := Lax641446.RepresentativeGap.reduction (22*h) (by positivity)
  let J := fun F => graphAt (K F) (1/22) 0 h
  refine ⟨W/22 + h,J,writer.graphs _ _ _,?_⟩
  intro F
  let n := (K F).graph.n
  have hn : (0:ℚ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (K F).graph.two_le
  have eqcut (S : Finset (Fin n)) : (J F).cutCapacity S =
      (K F).graph.cutCapacity (rounded (K F) S) / 22 + ((h:ℚ)/n) * moved (K F) S := by
    simp only [J, graphAt, cut_formula]
    push_cast
    simp [n, div_eq_mul_inv,mul_comm]
  refine ⟨?_,?_,?_⟩
  · have ht := total_bound (K F) (1/22) ((h:ℚ)/n) (by norm_num) (by positivity)
    have heq : totalWeight (J F) = totalWeight (attach (K F) (1/22) ((h:ℚ)/n) (by norm_num) (by positivity)) := by
      simp [J,graphAt,n]
    rw [heq]
    have : ((h:ℚ)/n)* (K F).graph.n = h := div_mul_cancel₀ _ hn.ne'
    rw [this] at ht
    linarith [weight F]
  · intro sat
    obtain ⟨S,fix,bal,le⟩ := yes F sat
    refine ⟨S,bal,?_⟩
    rw [eqcut, fix]
    have hm : moved (K F) S = 0 := by simp [moved,fix]
    rw [hm]; push_cast; linarith
  · intro unsat
    change ∀ S : Finset (Fin n), (h:ℚ) * demand S / (n:ℚ)^2 ≤ (J F).cutCapacity S
    intro S
    let U := rounded (K F) S
    have fix : rounded (K F) U = U := by ext v; simp [U,rounded, (K F).fixed]
    have coherent : (22*h : ℚ) * demand U / (n:ℚ)^2 ≤ (K F).graph.cutCapacity U := by
      by_cases proper : IsCut U
      · have b := (no F unsat U fix proper).le
        push_cast at b
        exact b
      · have ub : U.card ≤ n := by simpa using U.card_le_univ
        have endpoints : U.card = 0 ∨ U.card = n := by unfold IsCut at proper; change ¬(0 < U.card ∧ U.card < n) at proper; omega
        have hd : demand U = 0 := by rcases endpoints with e|e <;> simp [demand,e,n] at *
        rw [hd,mul_zero,zero_div]
        exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (K F).graph.nonnegative u v
    rw [eqcut]
    change (h:ℚ) * demand S / (n:ℚ)^2 ≤ (K F).graph.cutCapacity U / 22 + ((h:ℚ)/n)*moved (K F) S
    exact pay_for_moves (by positivity) hn (demand_change (K F) S) coherent

end Lax641446Proofs.ReweightedInstances
