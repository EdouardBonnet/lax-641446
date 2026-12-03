import Lax641446.CleanRelations
import Lax641446Proofs.QuadraticLines
import Lax641446Proofs.CleanSets
import Mathlib.Tactic

namespace Lax641446Proofs.CleanRelations
open Lax641446.CleanRelations Lax641446.QuadraticLines Lax641446.MaskedParity
open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.FourCalibration
open Lax641446.LineSupport Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open scoped Classical BigOperators
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

theorem prob_mono (D : Law A) {p q : A → Prop} (imp : ∀ a, p a → q a) : eventProb D p ≤ eventProb D q := by
  apply mean_mono; intro a
  by_cases hp : p a
  · simp [hp,imp a hp]
  · simp only [hp,ite_false]; split <;> norm_num

theorem prob_nonneg (D : Law A) (p : A → Prop) : 0 ≤ eventProb D p := by
  apply mean_nonneg; intro a; split <;> norm_num

theorem prob_or (D : Law A) (p q : A → Prop) :
    eventProb D (fun a => p a ∨ q a) ≤ eventProb D p + eventProb D q := by
  unfold eventProb; rw [← mean_add]
  apply mean_mono; intro a; by_cases hp : p a <;> by_cases hq : q a <;> simp [hp,hq]

theorem prob_any {I : Type} [Fintype I] (D : Law A) (p : I → A → Prop) :
    eventProb D (fun a => ∃ i, p i a) ≤ ∑ i, eventProb D (p i) := by
  unfold eventProb mean
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=I)) (t:=Finset.univ (α:=A))]
  apply Finset.sum_le_sum; intro a _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (D.nonnegative a)
  have nn (i : I) : (0:ℝ) ≤ (if p i a then 1 else 0) := by split <;> norm_num
  split
  · rename_i existsI; obtain ⟨i,hi⟩ := existsI
    simpa [hi] using Finset.single_le_sum (s:=Finset.univ) (fun j _ => nn j) (Finset.mem_univ i)
  · exact Finset.sum_nonneg fun i _ => nn i

theorem markov (D : Law A) (g : A → ℝ) (nn : ∀ a, 0 ≤ g a) {δ : ℝ} (pos : 0 < δ)
    (small : mean D g ≤ δ^2) : eventProb D (fun a => δ < g a) ≤ δ := by
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [eventProb,← mean_scale]
  refine (mean_mono D (fun a => ?_)).trans (small.trans_eq (sq δ))
  by_cases high : δ < g a
  · simpa [high] using high.le
  · simpa [high] using nn a

theorem prob_uniform [Nonempty A] (p : A → Prop) :
    eventProb (uniform A inferInstance) p = density (Finset.univ.filter p) := by
  simp [eventProb,mean_uniform,Fintype.expect_eq_sum_div_card,density]

theorem prob_membership [Nonempty A] (s : Finset A) :
    eventProb (uniform A inferInstance) (fun a => a∈s) = density s := by
  rw [prob_uniform]; congr 1; ext a; simp

theorem prob_out (D : Law A) (s : Finset A) :
    eventProb D (fun a => a∉s) = ∑ a ∈ (Finset.univ \ s), D.weight a := by
  unfold eventProb mean
  have setEq : Finset.univ \ s = Finset.univ.filter (fun a => a∉s) := by ext; simp
  rw [setEq,Finset.sum_filter]; apply Finset.sum_congr rfl
  intro a _; by_cases h : a∈s <;> simp [h]

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

theorem prob_step (D : Law V) (s : Finset V) (x : V) :
    eventProb D (fun h => x+h∈s) = stepMass D.weight s x := by
  apply Finset.sum_congr rfl; intro h _; by_cases yes : x+h∈s <;> simp [yes]

omit [Fintype K] in
theorem scalar_weight (D : Law V) (preserves : ∀ (a : Kˣ) (f : V → ℝ),
    mean D (fun h => f ((a:K) • h)) = mean D f) (a : Kˣ) (h : V) :
    D.weight ((a:K) • h) = D.weight h := by
  have eq := preserves a (fun k => if k=(a:K) • h then 1 else 0)
  have inj : Function.Injective (fun k : V => (a:K) • k) := (MulAction.toPerm a).injective
  simpa [mean,inj.eq_iff] using eq.symm

omit [Fintype K] in
theorem prob_scale (D : Law V) (scalar : ∀ (a : Kˣ) (h : V), D.weight ((a:K) • h) = D.weight h)
    (a : Kˣ) (p : V → Prop) : eventProb D (fun h => p ((a:K) • h)) = eventProb D p := by
  change (∑ h, D.weight h * (if p ((a:K) • h) then 1 else 0)) = _
  calc
    _ = ∑ h : V, D.weight ((a:K) • h) * (if p ((a:K) • h) then 1 else 0) :=
      Finset.sum_congr rfl fun h _ => by rw [scalar]
    _ = _ := Equiv.sum_comp (MulAction.toPerm a) (fun h : V => D.weight h * (if p h then 1 else 0))

omit [Fintype K] [Fintype V] in
theorem discrepancy_line (f : V → K) (t : Times K) (x h k : V)
    (lines : ∀ i, Line f (x+t i • h) k) : Line (fun y => discrepancy f t y h) x k := by
  choose p deg values using lines
  refine ⟨∑ i, Polynomial.C (weight t i:K)*p i,Polynomial.natDegree_sum_le_of_forall_le _ _
    (fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans (deg i)),?_⟩
  intro a; simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,values,discrepancy]
  apply Finset.sum_congr rfl; intro i _; rw [add_right_comm x]

/--
---
conclusion: Lax641446.CleanRelations.clean
---
Select directions and bases by Markov's inequality. For a failing clean
relation, all 4 positions have small line-failure probability. In any jointly
good direction their weighted discrepancy is a quadratic through a nonzero
value. Its support has high return probability, and excluding missing
positions costs at most 4 times the entry budget. The internal-edge bound
contradicts this for a nonempty set of failing clean relations.
-/
theorem clean (D : Law V) (f : V → K) (δ μ γ : ℝ) (pos : 0 < δ) (hγ : 0 < γ)
    (small : 2*δ+μ < γ/2) (margin : δ+μ < 1-4*γ-4*δ-2/(Fintype.card Kˣ:ℝ))
    (scalar : ∀ (a : Kˣ) (h : V), D.weight ((a:K) • h) = D.weight h)
    (mix : InternalEdgeBound D.weight μ) (rare : failure D f ≤ δ^2) :
    (∀ (a : Kˣ) (h : V), (a:K) • h ∈ selected f δ ↔ h ∈ selected f δ) ∧
    eventProb D (fun h => h ∉ selected f δ) ≤ δ ∧
    ∃ M : Finset V, density M ≤ 2*δ ∧ (∀ x ∉ M, stepMass D.weight M x ≤ γ) ∧ Valid f (selected f δ) M := by
  let U := uniform V inferInstance
  let bad (x h : V) := ¬Line f x h
  let dir (h : V) := eventProb U (fun x => bad x h)
  let base (x : V) := eventProb D (bad x)
  have hd (h : V) : h∈selected f δ ↔ dir h ≤ δ  := by
    simp only [Lax641446.CleanRelations.selected,Finset.mem_filter,Finset.mem_univ,true_and,dir,U,prob_uniform]
    apply Iff.of_eq
    congr 2
    ext x; simp [bad]
  have rare₁ : mean U base ≤ δ^2 := by simpa only [U,mean_uniform,base,bad,Lax641446.CleanRelations.failure] using rare
  have rare₂ : mean D dir ≤ δ^2 := by
    dsimp only [dir,eventProb]
    rw [mean_swap]; exact rare₁
  refine ⟨?_,?_,?_⟩
  · intro a h; rw [hd,hd]
    have eq (x : V) : Line f x ((a:K) • h) ↔ Line f x h := by
      refine ⟨fun line => ?_,QuadraticLines.scale_line a⟩
      simpa [smul_smul] using QuadraticLines.scale_line a⁻¹ line
    simp only [dir,bad,eq]
  · exact (prob_mono D (fun h nh => lt_of_not_ge (fun le => nh ((hd h).mpr le)))).trans
      (markov D dir (fun h => prob_nonneg _ _) pos rare₂)
  let M₀ := Finset.univ.filter (fun x => δ < base x)
  have rareM : density M₀ ≤ δ := by
    rw [← prob_uniform]; exact markov U base (fun x => prob_nonneg _ _) pos rare₁
  obtain ⟨M,incl,dens,entry⟩ := Lax641446.CleanSets.close D δ μ γ hγ small mix M₀ rareM
  refine ⟨M,dens,fun x hx => (entry x hx).le,?_⟩
  intro h hh y t assigned
  let z (x : V) (i : Fin 4) := x+t i • h
  let g (x : V) := discrepancy f t x h
  let J := Finset.univ.filter (fun x => (∀ i, z x i∉M) ∧ g x ≠ 0)
  have jSmall : density J ≤ δ := by
    rw [← prob_membership J]
    refine (prob_mono U (fun x fail line => (Finset.mem_filter.mp fail).2.2 (QuadraticLines.relation_of_line line t))).trans ((hd h).mp hh)
  by_contra ne
  have nonempty : J.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,assigned,ne⟩⟩
  let lb := 1-4*δ-2/(Fintype.card Kˣ:ℝ)-4*γ
  have point (x : V) (hx : x∈J) : lb ≤ stepMass D.weight J x := by
    obtain ⟨cleanAt,nz⟩ := (Finset.mem_filter.mp hx).2
    let G := Finset.univ.filter (fun k => ∀ i, Line f (z x i) k)
    have badLines (i : Fin 4) : base (z x i) ≤ δ := by
      by_contra! high
      exact cleanAt i (incl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,high⟩))
    have loss : eventProb D (fun k => k∉G) ≤ 4*δ := by
      have cover : eventProb D (fun k => k∉G) ≤ eventProb D (fun k => ∃ i, bad (z x i) k) :=
        prob_mono D (fun k hk => by simpa [G,bad] using hk)
      refine cover.trans ((prob_any D _).trans ?_)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 4) _ => badLines i)
    have ret := Lax641446.LineSupport.return_at g D.weight G 2 (4*δ) D.nonnegative D.total scalar
      (by rwa [← prob_out]) x nz (fun k hk => discrepancy_line f t x h k (Finset.mem_filter.mp hk).2)
    let dirty (i : Fin 4) (k : V) := z x i+k∈M
    have dirtyLoss : eventProb D (fun k => ∃ i, dirty i k) ≤ 4*γ := by
      refine (prob_any D _).trans ?_
      have cap (i : Fin 4) : eventProb D (dirty i) ≤ γ :=
        (prob_step D M (z x i)).le.trans (entry _ (cleanAt i)).le
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 4) _ => cap i)
    have cover : eventProb D (fun k => x+k ∈ support g) ≤
        eventProb D (fun k => x+k ∈ J) + eventProb D (fun k => ∃ i, dirty i k) := by
      refine (prob_mono D (q:=fun k => x+k∈J ∨ ∃ i, dirty i k) (fun k yes => ?_)).trans (prob_or D _ _)
      by_cases dirtyAt : ∃ i, dirty i k
      · exact Or.inr dirtyAt
      left; apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,fun i dirtyI => dirtyAt ⟨i,?_⟩,(Finset.mem_filter.mp yes).2⟩
      simpa only [dirty,z,add_right_comm x k] using dirtyI
    rw [prob_step,prob_step] at cover
    dsimp [lb]; norm_num only [Nat.cast_ofNat] at ret; linarith only [ret,cover,dirtyLoss]
  have total := (Finset.sum_le_sum fun x hx => point x hx).trans (mix J nonempty)
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have cap := (mul_le_mul_iff_right₀ (show (0:ℝ) < J.card by exact_mod_cast Finset.card_pos.mpr nonempty)).mp total
  dsimp [lb] at cap; linarith only [cap,jSmall,margin]

end
end Lax641446Proofs.CleanRelations
