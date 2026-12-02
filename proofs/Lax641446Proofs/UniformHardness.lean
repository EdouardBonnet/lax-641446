import Lax641446.UniformHardness
import Lax641446Proofs.FiniteCuts
import Lax641446.RepresentativeGap
import Lax641446.GapEstimates
import Mathlib.Tactic

namespace Lax641446Proofs.UniformHardness

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters
open Lax641446.CompiledInstances

private theorem moved_zero_iff (K : Core) (S : Finset (Fin K.graph.n)) :
    moved K S = 0 ↔ rounded K S = S := by
  simp only [moved,Nat.add_eq_zero_iff,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Finset.Subset.antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩

/--
---
conclusion: Lax641446.UniformHardness.hardness
---
Use threshold $10^{12}/n^2$. The balanced cut avoids all coherence edges. In a negative instance a cut either pays for a coherence edge or is a union covered by the representative gap.
-/
theorem hardness (C : ℝ) (hC : 1 < C) : HasGapReduction C := by
  obtain ⟨q, hq'⟩ := exists_nat_gt (C * 10^12)
  have hq : 0 < q := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < C * 10^12) hq')
  obtain ⟨W,K,writer,_,yes,no⟩ := Lax641446.RepresentativeGap.reduction q hq
  let R := fun F => instanceAt (K F) 1 (2*q) 0 (10^12) (by norm_num)
  obtain ⟨time,size⟩ := writer.instances 1 (2*q) 0 (10^12) (by norm_num)
  refine ⟨R,time,size,?_,?_⟩
  · intro F hs
    obtain ⟨S,fix,bal,cap⟩ := yes F hs
    let n := (K F).graph.n
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (K F).graph.two_le
    have ok : IsCut S := by obtain ⟨h₁,h₂⟩ := bal; change 0 < S.card ∧ S.card < n; change n ≤ _ at h₁ h₂; omega
    have hc : (R F).graph.cutCapacity S ≤ 22 := by
      unfold R instanceAt graphAt
      rw [Lax641446.Clusters.cut_formula, fix, (moved_zero_iff _ _).mpr fix]
      simpa using cap
    have lemin : (R F).graph.phi ≤ (R F).graph.cutRatio S := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨S,mem_cuts.mpr ok,rfl⟩)
    apply lemin.trans
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hsle : S.card ≤ n := Lax641446Proofs.FiniteCuts.cut_card_le _ S
    obtain ⟨lo,hi⟩ := bal
    change n ≤ _ at lo hi
    have hlo : (n:ℝ) ≤ 40000 * S.card := by exact_mod_cast lo
    have hhi : (n:ℝ) ≤ 40000 * ((n-S.card : ℕ):ℝ) := by exact_mod_cast hi
    rw [Nat.cast_sub hsle] at hhi
    have h₁ : (1:ℝ)/40000 ≤ S.card / (n:ℝ) := (le_div_iff₀ hnr).mpr (by linarith)
    have h₂ : (1:ℝ)/40000 ≤ 1 - S.card / (n:ℝ) := by
      have t : (S.card : ℝ) / n ≤ 1 - 1 / 40000 := (div_le_iff₀ hnr).mpr (by linarith)
      linarith
    have bound := Lax641446.GapEstimates.completeness_ratio hnr h₁ h₂
      (show ((R F).graph.cutCapacity S : ℝ) ≤ 22 by exact_mod_cast hc)
    have eqden : (n:ℝ)^2 * (S.card / (n:ℝ) * (1-S.card/(n:ℝ))) =
        S.card * ((n-S.card : ℕ):ℝ) := by rw [Nat.cast_sub hsle]; field_simp
    rw [eqden] at bound
    change (R F).graph.cutCapacity S / ((S.card:ℚ) * (n - S.card : ℕ)) ≤ 10^12 / (n:ℚ)^2
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact bound.le
  · intro F hF
    let n := (K F).graph.n
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (K F).graph.two_le
    have hnq : (0:ℚ) < n := by exact_mod_cast hn
    have att : ∃ S : Finset (Fin (K F).graph.n), IsCut S ∧
        (R F).graph.cutRatio S = (R F).graph.phi := attained (R F).graph
    obtain ⟨S,hS,he⟩ := att
    rw [← he]
    have hD : 0 < demand S := Lax641446Proofs.FiniteCuts.cut_denominator_pos (K F).graph hS
    have lower : (q:ℚ) * demand S / (n:ℚ)^2 < (R F).graph.cutCapacity S := by
      have eq : (R F).graph.cutCapacity S = (K F).graph.cutCapacity (rounded (K F) S) +
          2*q*moved (K F) S := by
        calc
          _ = _ := Lax641446.Clusters.cut_formula (K F) ((1:ℚ≥0):ℚ)
            (((2*(q:ℚ≥0) : ℚ≥0):ℚ) + ((0:ℚ≥0):ℚ) / (K F).graph.n) (by positivity) (by positivity) S
          _ = _ := by push_cast; ring
      rw [eq]
      by_cases fix : rounded (K F) S = S
      · rw [fix, (moved_zero_iff _ _).mpr fix]; simpa using no F hF S fix hS
      · have hm : 1 ≤ moved (K F) S := Nat.one_le_iff_ne_zero.mpr (fun h => fix ((moved_zero_iff _ _).mp h))
        have he : 0 ≤ (K F).graph.cutCapacity (rounded (K F) S) :=
          Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => (K F).graph.nonnegative u v
        have htotal : demand S ≤ (n:ℚ)^2 := by
          rw [pow_two]; exact mul_le_mul (by exact_mod_cast hS.2.le) (by exact_mod_cast Nat.sub_le n S.card) (by positivity) hnq.le
        have lhs : (q:ℚ)*demand S/(n:ℚ)^2 ≤ q := (div_le_iff₀ (sq_pos_of_pos hnq)).mpr
          (mul_le_mul_of_nonneg_left htotal (by positivity))
        apply lhs.trans_lt
        have := mul_le_mul_of_nonneg_left (show (1:ℚ) ≤ moved (K F) S by exact_mod_cast hm) (show (0:ℚ) ≤ 2*q by positivity)
        have qp : (0:ℚ) < q := by exact_mod_cast hq
        linarith
    have ratio : (q:ℚ)/(n:ℚ)^2 < (R F).graph.cutRatio S := by
      apply (lt_div_iff₀ hD).mpr
      simpa only [div_mul_eq_mul_div] using lower
    have ratioR : (q:ℝ)/(n:ℝ)^2 < ((R F).graph.cutRatio S : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow] using (Rat.cast_lt (K := ℝ)).mpr ratio
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    change C * (((10^12 / (n:ℚ)^2 : ℚ):ℝ)) < _
    push_cast
    rw [mul_div_assoc']
    exact ((div_lt_div_iff_of_pos_right (sq_pos_of_pos hnr)).mpr hq').trans ratioR

end Lax641446Proofs.UniformHardness
