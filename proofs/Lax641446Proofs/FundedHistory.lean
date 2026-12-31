import Lax641446.FundedHistory
import Lax641446Proofs.ScoreFunding
import Lax641446Proofs.HistoryNoise

namespace Lax641446Proofs.FundedHistory
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ExteriorSelection
open Lax641446.PresentedTrials Lax641446.RoundedScores Lax641446.ScoreKeys
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.FundedHistory.exists_plan
---
The empty cell count is one and each subsequent count is a power of two.
Apply the sequential rational schedule to these positive counts.
-/
theorem exists_plan (U : Parameters) (k : ℕ) : Nonempty (Plan U k) := by
  obtain ⟨ξ,ss,hξ,cap,len,paid,ad⟩ := Lax641446.ScoreFunding.Parameters.schedule U (cells k) (fun ss => pow_pos (by decide) _)
  exact ⟨⟨ξ,ss,hξ,cap,len,paid,ad⟩⟩

private theorem width (k : ℕ) (ss : List StageChoice) (l : ℕ) :
    Lax641446.ScoreHistory.endSize k l (ss.map live) = l+size k ss := by
  induction ss generalizing l with
  | nil => simp [Lax641446.ScoreHistory.endSize,size]
  | cons S ss ih => simp [Lax641446.ScoreHistory.endSize,Lax641446.ScoreHistory.nextSize,ih,size,live,Nat.add_assoc]

private theorem at_split {U : Parameters} {k : ℕ} {ξ : ℚ} (rest : List StageChoice) (S : StageChoice) (before : List StageChoice)
    (scheduled : U.Schedule (cells k) ξ (rest++S::before)) :
    U.Funded (cells k before) (15*(cells k before:ℝ)/(8*((before.head?.map StageChoice.noise).getD ξ:ℚ))) S := by
  induction rest with
  | nil => cases scheduled with | cons _ pay => exact pay
  | cons j rest ih => cases scheduled with | cons previous _ => exact ih previous

/--
---
conclusion: Lax641446.FundedHistory.at_stage
---
Reverse the chronological split at the chosen stage. Removing the later
choices leaves exactly the funding decision made after the preceding
choices. The parent width is their total number of stored query names.
-/
theorem at_stage {U : Parameters} {k : ℕ} (A : Plan U k) (before : List StageChoice) (S : StageChoice)
    (later : List StageChoice) (atStage : A.choices.reverse=before++S::later) :
    let J := 2^(Lax641446.ScoreHistory.endSize k 0 (before.map live))
    U.Funded J (15*(J:ℝ)/(8*((before.getLast?.map StageChoice.noise).getD A.initial:ℚ))) S := by
  have rev := congrArg List.reverse atStage
  simp [List.append_assoc] at rev
  have paid := A.funded
  rw [rev] at paid
  have p := at_split later.reverse S before.reverse paid
  simpa [width,Lax641446.FundedHistory.cells,size,List.map_reverse] using p

private theorem each {U : Parameters} {k : ℕ} {ξ : ℚ} {ss : List StageChoice}
    (h : U.Schedule (cells k) ξ ss) : ∀ S∈ss, ∃ J Λ, U.Funded J Λ S := by
  induction h with
  | nil => simp
  | cons _ paid ih => intro S mem; rcases List.mem_cons.mp mem with rfl | mem; exact ⟨_,_,paid⟩; exact ih _ mem

/--
---
conclusion: Lax641446.FundedHistory.stages
---
Restoring both halves of an even stage recovers its original number of
slots. Reversing the list preserves admissibility. Each active scale,
replacement rate and smoothing radius then satisfies its own bound
from the same funding decision.
-/
theorem stages {U : Parameters} {k : ℕ} (A : Plan U k) :
    A.history.length=U.stages ∧
    Lax641446.DemandSlots.Admissible U.p (Lax641446.FrozenScoreExperiment.stages A.history) ∧
    (∀ j∈A.history, j.count*j.scale^2*U.p*U.stages ≤ 4 ∧ Lax641446.ScoreHistory.allocation U.p U.stages j ≤ U.cap) ∧
    (∀ i, 0<A.radius i ∧ A.radius i≤U.cap) := by
  have chosen := each A.funded
  have len : A.history.length=U.stages := by simp [Plan.history,A.length]
  have restored : Lax641446.FrozenScoreExperiment.stages A.history=(A.choices.map StageChoice.stage).reverse := by
    rw [Lax641446.FrozenScoreExperiment.stages,Plan.history,←List.map_reverse,List.map_map]
    apply List.map_congr_left
    intro S mem
    obtain ⟨_,_,pay⟩ := chosen S (List.mem_reverse.mp mem)
    obtain ⟨z,hz⟩ := pay.even
    change Lax641446.DemandSlots.Stage.mk (2*(S.slots/2)) S.scale = ⟨S.slots,S.scale⟩
    congr 1
    omega
  refine ⟨len,?_,?_,?_⟩
  · rw [restored]
    simpa [Lax641446.DemandSlots.Admissible] using A.admissible
  · intro j mem
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,pay⟩ := chosen S (List.mem_reverse.mp hs)
    have rate : (live S).rate=(S.replacement:ℝ) := by
      have h0 : 0≤(S.replacement:ℝ) := by exact_mod_cast pay.rate_pos.le
      simp [live,min_eq_right (pay.rate_half.trans (by norm_num : (1:ℝ)/2≤1)),max_eq_right h0]
    constructor
    · have le : (((S.slots/2:ℕ):ℝ))≤S.slots := by exact_mod_cast Nat.div_le_self S.slots 2
      change ((S.slots/2:ℕ):ℝ)*(S.scale:ℝ)^2*U.p*U.stages≤4
      calc _ = (U.p*(S.scale:ℝ)^2*U.stages)*(S.slots/2:ℕ) := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left le (mul_nonneg (mul_nonneg U.p_pos.le (sq_nonneg _)) (Nat.cast_nonneg _))).trans pay.scale_upper
    · simpa only [Lax641446.ScoreHistory.allocation,rate,Parameters.displacement] using pay.displacement_cap
  · intro i
    have initial : (0:ℝ)<A.initial := by exact_mod_cast A.initial_pos
    cases i with
    | zero => exact ⟨initial,A.initial_cap⟩
    | succ i =>
      change 0 < ((((A.choices.reverse[i]?).map StageChoice.noise).getD A.initial:ℚ):ℝ) ∧ _
      simp only [Plan.radius]
      cases eq : A.choices.reverse[i]? with
      | none => exact ⟨initial,A.initial_cap⟩
      | some S =>
        have mem := List.mem_of_getElem? eq
        obtain ⟨_,_,pay⟩ := chosen S (List.mem_reverse.mp mem)
        exact ⟨by exact_mod_cast pay.noise_pos,pay.noise_cap⟩

/--
---
conclusion: Lax641446.FundedHistory.demand
---
Use the original primary law on the restored even stages. Evaluation at
an arbitrary assignment commutes with the independent slot updates.
-/
theorem demand {U : Parameters} {k b : ℕ} (A : Plan U k) {M : Tests b} (P : Sampler M k)
    (old : Names b 0) (w : Assignment b) (g : ℝ → ℝ) (mg : Measurable g)
    (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (∫ x, g (Lax641446.FrozenScoreExperiment.score old A.history 0 x w) ∂Lax641446.FrozenScoreExperiment.law P 0 A.history) =
      Lax641446.TruthSlots.stack (Lax641446.WidthThreshold.vertical M none)
        (Lax641446.DemandSlots.scales (Lax641446.FrozenScoreExperiment.stages A.history)) (fun B => g (B w)) 0 :=
  Lax641446.FrozenScoreExperiment.evaluated P old A.history w g mg bounded

private theorem radii (ss : List Lax641446.ScoreHistory.Stage) (ξ : ℕ → ℝ) (t : ℕ) (d : ℝ) (h : ∀ i, ξ i≤d) (hd : 0≤d) :
    Lax641446.HistoryNoise.budget ss ξ t ≤ (t+1:ℕ)*d := by
  induction ss generalizing t ξ with
  | nil =>
    apply (h 0).trans
    have ht : (1:ℝ)≤(t+1:ℕ) := by exact_mod_cast Nat.succ_pos t
    simpa using mul_le_mul_of_nonneg_right ht hd
  | cons S ss ih =>
    cases t with
    | zero => simpa [Lax641446.HistoryNoise.budget] using h 0
    | succ t =>
      have le := add_le_add (h 0) (ih (fun i => ξ (i+1)) t (fun _ => h _))
      simp only [Lax641446.HistoryNoise.budget,Nat.cast_add,Nat.cast_one] at *
      linarith

/--
---
conclusion: Lax641446.FundedHistory.cumulative
---
At successive stage indices the accumulated truth displacements and
the earlier smoothing radii each contribute at most one cap per
stage. Multiplying by the cumulative comparison weight gives exactly
half the allocated budget as an upper bound.
-/
theorem cumulative {U : Parameters} {k b : ℕ} (A : Plan U k) {M : Tests b} (P : Sampler M k)
    (old : Names b 0) (w : Assignment b) (j : ℕ) (valid : j<U.stages) :
    let law := (Lax641446.FrozenScoreExperiment.law P 0 A.history).prod (Lax641446.HistoryNoise.noiseLaw k 0 A.history A.radius)
    let d := fun z : Lax641446.FrozenScoreExperiment.Sample M k 0 A.history × Lax641446.HistoryNoise.Noise k 0 A.history =>
      Lax641446.FrozenScoreExperiment.score old A.history (j+1) z.1 w +
        Lax641446.HistoryNoise.shift old A.history j z.1.2 z.2 w - Lax641446.FrozenScoreExperiment.score old A.history 0 z.1 w
    U.T*U.stages/U.e*(∫ z, |d z| ∂law) ≤ U.budget/2 := by
  obtain ⟨length,_,active,radius⟩ := Lax641446.FundedHistory.stages A
  have h := Lax641446.HistoryNoise.cumulative P U.p U.stages U.p_pos U.stages_pos old A.history
    (fun S mem => (active S mem).1) A.radius (fun i => (radius i).1) (j+1) j w
  have cap : 0≤U.cap := (radius 0).1.le.trans (radius 0).2
  have cost := List.sum_le_card_nsmul ((A.history.take (j+1)).map (Lax641446.ScoreHistory.allocation U.p U.stages))
    U.cap (by intro x hx; obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hx; exact (active S (List.mem_of_mem_take hs)).2)
  have small : j+1≤U.stages := valid
  have nle : (((j+1:ℕ):ℝ))≤U.stages := by exact_mod_cast small
  simp only [List.length_map,List.length_take,length,Nat.min_eq_left small,nsmul_eq_mul] at cost
  have noise := radii A.history A.radius j U.cap (fun i => (radius i).2) cap
  have bound := (h.2.trans (add_le_add cost noise))
  have twice : (j+1:ℕ)*U.cap + (j+1:ℕ)*U.cap ≤ 2*U.stages*U.cap := by
    nlinarith only [mul_le_mul_of_nonneg_right nle cap]
  exact (mul_le_mul_of_nonneg_left (bound.trans twice) (div_nonneg (mul_nonneg U.T_pos.le (Nat.cast_nonneg _)) U.e_pos.le)).trans_eq
    (Lax641446.ScoreFunding.Parameters.total U).1
end
end Lax641446Proofs.FundedHistory
