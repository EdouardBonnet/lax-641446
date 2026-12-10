import Lax641446.MatchedGradients
import Lax641446Proofs.TimedSlot
import Lax641446Proofs.EmpiricalGradients
import Lax641446Proofs.ScorePathForcing
import Lax641446Proofs.WidthThreshold

namespace Lax641446Proofs.MatchedGradients
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.SharedSlotPath Lax641446.GradientChain
open Lax641446.MarkedTrials Lax641446.ScorePathMenu Lax641446.FiniteWeights Lax641446.WidthThreshold
open Lax641446.MatchedGradients Lax641446.AdaptiveSlot
noncomputable section
open scoped Classical
variable {b k n r : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

private def paid (D : Test H M) (eq : n+r=D.count) (x : History H M) :=
  Finset.univ.filter fun u => x∈Lax641446.EmpiricalGradients.event D n r eq u ∨
    ¬ ∃ w, Lax641446.HistoryPath.address H.history (D.pre.length+1) x w=u

private theorem sum_paid (D : Test H M) (eq : n+r=D.count) (h : Score b → Bool) (mh : Measurable h) (x : History H M) :
    (∑ u ∈ paid D eq x, |vector (M:=M) H h (D.pre.length+1) x u|)=markedMass D eq h x := by
  let t := D.pre.length+1
  have valid : t≤H.history.length := by dsimp only [t]; rw [D.split,List.length_append,List.length_cons]; omega
  rw [paid,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  let E := Lax641446.EmpiricalGradients.event D n r eq u
  by_cases bad : x∈E
  · simp only [E] at bad
    simp only [bad,true_or,if_true,Set.indicator_of_mem]
  · have pay : E.indicator (fun y => |vector (M:=M) H h t y u|) x=0 := Set.indicator_of_notMem bad _
    rw [pay]
    change (if x∈E ∨ ¬∃ w, Lax641446.HistoryPath.address H.history t x w=u then |vector (M:=M) H h t x u| else 0)=0
    by_cases yes : ∃ w, Lax641446.HistoryPath.address H.history t x w=u
    · exact if_neg (not_or.mpr ⟨bad,not_not.mpr yes⟩)
    · rw [if_pos (Or.inr yes),Lax641446Proofs.TimedSlot.empty H t valid x h mh u (fun w eq => yes ⟨w,eq⟩),abs_zero]

private theorem range (D : Test H M) (eq : n+r=D.count) (hn : 0<n) (x : History H M)
    (a : Sample M k (2^(endSize k 0 D.pre)) → Bool) : 0≤frequency D eq x a ∧ frequency D eq x a≤1 := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  unfold frequency
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => by cases a (sample D ((i.castAdd r).cast eq) x) <;> norm_num [indicator]) np.le
  · rw [div_le_iff₀ np,one_mul]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin n) _ =>
      show indicator (a (sample D ((i.castAdd r).cast eq) x))≤1 by cases a (sample D ((i.castAdd r).cast eq) x) <;> norm_num [indicator])).trans_eq (by simp)

private theorem small (D : Test H M) (eq : n+r=D.count) (x : History H M) (u)
    (skip : u∉paid D eq x) :
    let w := representative D x u
    let z := fun v : Fin (n+r) => sample D (v.cast eq) x
    z∉marked M k (2^(endSize k 0 D.pre)) n r D.stage.rate w := by
  dsimp only
  have off := fun h => skip (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have yes : ∃ w, Lax641446.HistoryPath.address H.history (D.pre.length+1) x w=u := by
    by_contra no
    exact off (Or.inr no)
  have at_w : Lax641446.HistoryPath.address H.history (D.pre.length+1) x (representative D x u)=u := by
    simpa only [representative,dif_pos yes] using yes.choose_spec
  intro hit
  exact off (Or.inl ⟨_,at_w,hit⟩)

private theorem freq_le (D : Test H M) (eq : n+r=D.count) (hn : 0<n) (x : History H M)
    (p : ℝ) (f : Sample M k (2^(endSize k 0 D.pre)) → Bool)
    (good : front n r (fun v => sample D (v.cast eq) x)∉event f p) :
    frequency D eq x f≤2*p := by
  have hi : (∑ i : Fin n, indicator (f (sample D ((i.castAdd r).cast eq) x))) ≤ 2*n*p := le_of_not_gt good
  exact (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast hn)).mpr (hi.trans_eq (by ring))

/--
---
conclusion: Lax641446.MatchedGradients.defect
---
On every occupied unmarked cell the tested descriptor has empirical
frequency at most twice its matching probability. The marking test
includes all descriptors, so it applies to this choice at the current
history. Add empty cells to the exceptional set at zero gradient cost
and apply the match-weighted defect inequality.
-/
theorem defect (D : Test H M) (eq : n+r=D.count) (hn : 0<n) (h : Score b → Bool) (mh : Measurable h) (x : History H M)
    (m : Mode M) (d : Descriptor D) (sgn : Fin (count k H.history (D.pre.length+1)) → ℝ) (hs : ∀ u, |sgn u|≤1)
    (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) :
    let K := vector (M:=M) H h (D.pre.length+1) x
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    let loss := ∑ u, (|K u|-sgn u*K u)
    loss*(frequency D eq x (tagMatch m d)/β) ≤ 2*loss+(2/β)*markedMass D eq h x := by
  let K := vector (M:=M) H h (D.pre.length+1) x
  let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
  have bound := range D eq hn x (tagMatch m d)
  have off (u) (good : u∉paid D eq x) : frequency D eq x (tagMatch m d)≤2*β :=
    freq_le D eq hn x β _ (fun hit => small D eq x u good (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(m,d),hit⟩))))
  have dec := Lax641446Proofs.ScorePathForcing.defect (paid D eq x) K sgn hs β _ pos bound.1 bound.2 off
  rw [show (∑ u ∈ paid D eq x, |K u|)=markedMass D eq h x from sum_paid D eq h mh x] at dec
  exact dec

/--
---
conclusion: Lax641446.MatchedGradients.hit
---
Use the representative assignment of each occupied unmarked cell in
the empirical test for the specified vertical mode and descriptor.
Its hit-match frequency is at most twice the match probability times
the honest target. The unrestricted frequency is at most one and the
gradient on every empty cell vanishes.
-/
theorem hit (D : Test H M) (eq : n+r=D.count) (hn : 0<n) (h : Score b → Bool) (mh : Measurable h) (x : History H M)
    (v : Vertical M) (d : Descriptor D) (pos : 0<beta M (2^(endSize k 0 D.pre)) D.stage.rate) :
    let K := vector (M:=M) H h (D.pre.length+1) x
    let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
    (∑ u, |K u| *(frequency D eq x (verticalHit v d (representative D x u))/β)) ≤
      2*target M v*(∑ u, |K u|)+(1/β)*markedMass D eq h x := by
  let K := vector (M:=M) H h (D.pre.length+1) x
  let β := beta M (2^(endSize k 0 D.pre)) D.stage.rate
  let frac := fun u => frequency D eq x (verticalHit v d (representative D x u))
  have off (u) (good : u∉paid D eq x) : frac u≤2*β*target M v := by
    apply le_trans (freq_le D eq hn x (β*target M v) _ ?_) (by ring_nf; rfl)
    exact fun hit => small D eq x u good (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(.inl v,d),hit⟩)))
  have bd := Lax641446Proofs.ScorePathForcing.hit (paid D eq x) K frac β (target M v) pos
    (Lax641446Proofs.WidthThreshold.target_nonneg M v) (fun u => (range D eq hn x _).2) off
  rw [show (∑ u ∈ paid D eq x, |K u|)=markedMass D eq h x from sum_paid D eq h mh x] at bd
  exact bd

end
end Lax641446Proofs.MatchedGradients
