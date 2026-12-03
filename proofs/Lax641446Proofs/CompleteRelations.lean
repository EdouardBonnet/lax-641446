import Lax641446.CompleteRelations
import Lax641446Proofs.CleanRelations
import Mathlib.Tactic

namespace Lax641446Proofs.CompleteRelations
open Lax641446.MaskedParity Lax641446.QuadraticLines Lax641446.ExteriorSelection Lax641446.LineSupport
open Lax641446.CompleteRelations Lax641446.CleanRelations Lax641446.EntropyRounding
open Lax641446.PrefixLaws Lax641446Proofs.PrefixLaws Lax641446Proofs.CleanRelations
open Lax641446.FourCalibration Lax641446Proofs.FourCalibration
open scoped BigOperators Classical
noncomputable section

variable {A : Type} [Fintype A]

theorem prob_joint (D : Law A) (p : A × A → Prop) :
    eventProb (joint D D) p = mean D (fun h => eventProb D (fun k => p (h,k))) := mean_joint ..

theorem prob_fst (D : Law A) (p : A → Prop) :
    eventProb (joint D D) (fun e => p e.1) = eventProb D p := by
  rw [prob_joint]
  apply mean_congr; intro h _
  by_cases yes : p h <;> simp [eventProb,yes]

theorem prob_snd (D : Law A) (p : A → Prop) :
    eventProb (joint D D) (fun e => p e.2) = eventProb D p := by
  rw [prob_joint]; exact mean_const D (eventProb D p)

theorem has_success (D : Law A) (p : A → Prop) (small : eventProb D (fun a => ¬p a) < 1) : ∃ a, p a := by
  by_contra! no
  simp [eventProb,no] at small

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

omit [Fintype K] [Fintype V] in
theorem center (a : Fin 3 ↪ Kˣ) {f : V → K} {H M : Finset V} (valid : Valid f H M) {h : V}
    (good : h ∈ H) {y : V} (clean : y ∉ M) (axis : Assigned M a y h) : predict a f y h = f y := by
  apply Lax641446.QuadraticLines.interpolate
  apply valid h good
  intro i; refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [show nodes a 0 = 0 from rfl,zero_smul,add_zero] using clean
  · exact axis j

omit [Fintype K] in
theorem axis_loss (D : Law V) (a : Fin 3 ↪ Kˣ) (M : Finset V) (y : V) {γ : ℝ}
    (scalar : ∀ (b : Kˣ) (h : V), D.weight ((b:K) • h) = D.weight h)
    (entry : stepMass D.weight M y ≤ γ) : eventProb D (fun k => ¬Assigned M a y k) ≤ 3*γ := by
  have cap (i : Fin 3) : eventProb D (fun k => y+(a i:K) • k ∈ M) ≤ γ := by
    rw [prob_scale D scalar (a i) (fun h => y+h∈M),prob_step]; exact entry
  refine (prob_mono D (q:=fun k => ∃ i, y+(a i:K) • k∈M) (fun k h => by simpa [Assigned] using h)).trans
    ((prob_any D _).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 3) _ => cap i)

omit [Fintype K] [Fintype V] in
theorem sum_exchange {I J : Type} [Fintype I] [Fintype J] (b : I → K) (c : J → K) (s : I → J → K) :
    (∑ i, b i * ∑ j, c j * s i j) = ∑ j, c j * ∑ i, b i * s i j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

omit [Fintype K] [Fintype V] in
theorem grid (a : Fin 3 ↪ Kˣ) {f : V → K} {H M : Finset V} (valid : Valid f H M) (x h k : V)
    (hh : h∈H) (hk : k∈H) (axisH : Assigned M a x h) (axisK : Assigned M a x k)
    (points : ∀ i, Assigned M a (x+(a i:K) • h) k) : predict a f x h = predict a f x k := by
  let z (h : V) (i : Fin 3) := x+(a i:K) • h
  have row (i : Fin 3) : f (z h i) = predict a f (z h i) k := (center a valid hk (axisH i) (points i)).symm
  have col (j : Fin 3) : f (z k j) = predict a f (z k j) h := by
    apply (center a valid hh (axisK j) _).symm
    intro i; simpa only [z,add_right_comm x ((a j:K) • k)] using points i j
  change (∑ i, coefficient a i*f (z h i)) = ∑ j, coefficient a j*f (z k j)
  calc
    _ = ∑ i, coefficient a i * ∑ j, coefficient a j * f (z h i+(a j:K) • k) :=
      Finset.sum_congr rfl fun i _ => congrArg (coefficient a i * ·) (row i)
    _ = ∑ j, coefficient a j * ∑ i, coefficient a i * f (z h i+(a j:K) • k) := sum_exchange ..
    _ = _ := Finset.sum_congr rfl fun j _ => congrArg (coefficient a j * ·) (by
      rw [col j]; unfold predict; simp only [z,add_right_comm x ((a j:K) • k)])

theorem modal (D : Law V) (a : Fin 3 ↪ Kˣ) (f : V → K) (H M : Finset V) (x : V) (δ γ : ℝ)
    (scalar : ∀ (b : Kˣ) (h : V), D.weight ((b:K) • h) = D.weight h)
    (dirs : eventProb D (fun h => h∉H) ≤ δ) (clean : ∀ y ∉ M, stepMass D.weight M y ≤ γ)
    (entry : stepMass D.weight M x ≤ γ) (valid : Valid f H M) :
    ∃ m : K, eventProb D (fun k => ¬(Assigned M a x k ∧ predict a f x k = m)) ≤ 18*γ+2*δ := by
  let guess (k : V) := if Assigned M a x k then predict a f x k else 0
  let same (m : K) := eventProb D (fun k => guess k ≠ m)
  obtain ⟨m,_,minimal⟩ := (Finset.univ : Finset K).exists_min_image same Finset.univ_nonempty
  let P := joint D D
  let left (e : V × V) := e.1∉H ∨ ¬Assigned M a x e.1
  let right (e : V × V) := e.2∉H ∨ ¬Assigned M a x e.2
  let miss (i : Fin 3) (e : V × V) := x+(a i:K) • e.1 ∉ M ∧ ¬Assigned M a (x+(a i:K) • e.1) e.2
  have ax := axis_loss D a M x scalar entry
  have side : eventProb D (fun k => k∉H ∨ ¬Assigned M a x k) ≤ δ+3*γ := (prob_or D _ _).trans (add_le_add dirs ax)
  have l : eventProb P left ≤ δ+3*γ := (prob_fst D _).le.trans side
  have r : eventProb P right ≤ δ+3*γ := (prob_snd D _).le.trans side
  have each (i : Fin 3) : eventProb P (miss i) ≤ 3*γ := by
    rw [prob_joint]
    refine (mean_mono D (g:=fun _ => 3*γ) (fun h => ?_)).trans_eq (mean_const D _)
    let y := x+(a i:K) • h
    by_cases hy : y∈M
    · have zero : eventProb D (fun k => miss i (h,k)) = 0 := by
        have yes : x+(a i:K) • h ∈ M := hy
        simp [eventProb,miss,yes]
      rw [zero]; exact (prob_nonneg _ _).trans ax
    · exact (prob_mono D (fun k bad => bad.2)).trans (axis_loss D a M y scalar (clean y hy))
  have allmiss : eventProb P (fun e => ∃ i, miss i e) ≤ 9*γ := by
    refine (prob_any P _).trans ?_
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 3) _ => each i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
    linarith only [sum]
  have cover : eventProb P (fun e => guess e.2 ≠ guess e.1) ≤
      eventProb P (fun e => (left e ∨ right e) ∨ ∃ i, miss i e) := by
    apply prob_mono; intro e disagrees
    by_contra! none
    obtain ⟨⟨noL,noR⟩,noGrid⟩ := none
    have hl : e.1∈H ∧ Assigned M a x e.1 := by simpa [left] using noL
    have hr : e.2∈H ∧ Assigned M a x e.2 := by simpa [right] using noR
    have eq := grid a valid x e.1 e.2 hl.1 hr.1 hl.2 hr.2 (fun i => by
      by_contra absent; exact noGrid i ⟨hl.2 i,absent⟩)
    exact disagrees (by simpa [guess,hl.2,hr.2] using eq.symm)
  have pairs : eventProb P (fun e => guess e.2 ≠ guess e.1) ≤ 15*γ+2*δ := by
    have u := prob_or P (fun e => left e ∨ right e) (fun e => ∃ i, miss i e)
    have v := prob_or P left right
    linarith only [cover,u,v,l,r,allmiss]
  have mode : same m ≤ eventProb P (fun e => guess e.2 ≠ guess e.1) := by
    rw [prob_joint]
    exact (mean_const D (same m)).symm.le.trans (mean_mono D (fun h => minimal (guess h) (Finset.mem_univ _)))
  refine ⟨m,?_⟩
  have bad := prob_mono D (p:=fun k => ¬(Assigned M a x k ∧ predict a f x k = m))
    (q:=fun k => ¬Assigned M a x k ∨ guess k ≠ m) (fun k hk => by
      by_cases yes : Assigned M a x k
      · exact Or.inr (by simpa [guess,yes] using (fun e => hk ⟨yes,e⟩))
      · exact Or.inl yes)
  have union := prob_or D (fun k => ¬Assigned M a x k) (fun k => guess k ≠ m)
  change _ ≤ _ + same m at union
  linarith only [bad,union,ax,mode,pairs]

/--
---
conclusion: Lax641446.CompleteRelations.fill
---
Choose the modal prediction before fixing a relation. On a nonconstant
line only one of its 4 positions can be the newly assigned point. The
sum of the interpolation failure probabilities is at most 27γ+5δ. One
transverse direction therefore interpolates correctly at all 4 positions.
Its three translates are old assigned relations and have zero discrepancy.
-/
theorem fill (D : Law V) (a : Fin 3 ↪ Kˣ) (f : V → K) (H M : Finset V) (x : V)
    (δ γ : ℝ) (small : 27*γ+5*δ < 1)
    (scalar : ∀ (b : Kˣ) (h : V), D.weight ((b:K) • h) = D.weight h)
    (dirs : eventProb D (fun h => h∉H) ≤ δ)
    (clean : ∀ y ∉ M, stepMass D.weight M y ≤ γ)
    (entry : stepMass D.weight M x ≤ γ) (valid : Valid f H M) :
    ∃ m : K, Valid (Function.update f x m) H (M.erase x) := by
  obtain ⟨m,newLoss⟩ := modal D a f H M x δ γ scalar dirs clean entry valid
  let f' := Function.update f x m
  refine ⟨m,?_⟩
  intro h hh y t assigned
  change discrepancy f' t y h = 0
  by_cases zero : h=0
  · subst h
    apply QuadraticLines.relation_of_line _ t
    exact ⟨Polynomial.C (f' y),by simp,fun z => by simp⟩
  let pos (i : Fin 4) := y+t i • h
  have inj : Function.Injective pos := fun i j e => t.injective ((smul_left_injective K zero) (add_left_cancel e))
  have oldAt (i : Fin 4) (hx : pos i ≠ x) : pos i ∉ M := by
    intro mem; exact assigned i (Finset.mem_erase.mpr ⟨hx,mem⟩)
  by_cases hits : ∃ i, pos i = x
  swap
  · have ne (i : Fin 4) : pos i≠x := fun e => hits ⟨i,e⟩
    have vals (i : Fin 4) : f' (pos i) = f (pos i) := Function.update_of_ne (ne i) ..
    exact (Finset.sum_congr rfl fun i _ => congrArg ((weight t i:K) * ·) (vals i)).trans
      (valid h hh y t (fun i => oldAt i (ne i)))
  obtain ⟨j,hj⟩ := hits
  let ok (i : Fin 4) (k : V) := Assigned M a (pos i) k ∧ predict a f (pos i) k = f' (pos i)
  have atNew : eventProb D (fun k => ¬ok j k) ≤ 18*γ+2*δ := by simpa [ok,hj,f'] using newLoss
  have atOld (i : Fin 4) (hne : i ≠ j) : eventProb D (fun k => ¬ok i k) ≤ 3*γ+δ := by
    have nx : pos i≠x := fun e => hne (inj (e.trans hj.symm))
    have mem := oldAt i nx
    have bad := prob_mono D (p:=fun k => ¬ok i k) (q:=fun k => ¬Assigned M a (pos i) k ∨ k∉H)
      (fun k no => by
        by_cases ax : Assigned M a (pos i) k
        · right; intro hk; apply no
          exact ⟨ax,(center a valid hk mem ax).trans (Function.update_of_ne nx m f).symm⟩
        · exact Or.inl ax)
    exact bad.trans ((prob_or D _ _).trans (add_le_add (axis_loss D a M _ scalar (clean _ mem)) dirs))
  have four : eventProb D (fun k => ¬∀ i, ok i k) ≤ 27*γ+5*δ := by
    refine (prob_mono D (q:=fun k => ∃ i, ¬ok i k) (fun k bad => by simpa using bad)).trans
      ((prob_any D _).trans ?_)
    let cost (i : Fin 4) := eventProb D (fun k => ¬ok i k)
    change ∑ i, cost i ≤ _
    rw [← Finset.add_sum_erase Finset.univ cost (Finset.mem_univ j)]
    have other := Finset.sum_le_sum (s:=Finset.univ.erase j) (fun (i : Fin 4) (hi : i ∈ Finset.univ.erase j) =>
      atOld i (Finset.mem_erase.mp hi).1)
    change ∑ i ∈ Finset.univ.erase j, cost i ≤ _ at other
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at other
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at other
    change cost j ≤ _ at atNew
    linarith only [other,atNew]
  obtain ⟨k,allOk⟩ := has_success D _ (four.trans_lt small)
  have shifted (l : Fin 3) : discrepancy f t (y+(a l:K) • k) h=0 := by
    apply valid h hh; intro i
    simpa only [pos,add_right_comm y ((a l:K) • k)] using (allOk i).1 l
  change (∑ i, (weight t i:K)*f' (pos i)) = 0
  calc
    _ = ∑ i, (weight t i:K) * ∑ l, coefficient a l * f (pos i+(a l:K) • k) :=
      Finset.sum_congr rfl fun i _ => congrArg ((weight t i:K) * ·) (allOk i).2.symm
    _ = ∑ l, coefficient a l * ∑ i, (weight t i:K)*f (pos i+(a l:K) • k) := sum_exchange ..
    _ = ∑ l, coefficient a l * discrepancy f t (y+(a l:K) • k) h :=
      Finset.sum_congr rfl fun l _ => by simp only [discrepancy,pos,add_right_comm y ((a l:K) • k)]
    _ = 0 := by simp [shifted]

end
end Lax641446Proofs.CompleteRelations
